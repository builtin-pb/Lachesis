// harness CUBIN PLAN GPU0 GPU1 SEED
// GPU0: B in one stream; K1, W, K2 in another, K2 (and W if asked) with programmatic stream serialization allowed. GPU1: P.
// Every memory is mapped at two addresses, A and B, on both GPUs.
// Plan: NAME TRIGGER K2 | P K1 W K2 B: each kernel's `how` bits (probe.cu), -1 for a kernel left out | WIDE, W on every SM or one;
// WEARLY; PFIRST, P launched before the stream instead of last | HOME, the GPU of P's rows; MAPS, two letters: P's address for rows
// and flag, and GPU 0's | P's LEVER STORES, W's LEVER STORES | LAUNCHES. The rows between two blank lines alternate launch by launch.
#include "driver.hpp"
#include <algorithm>
#include <cstdint>
#include <sstream>

using u32 = std::uint32_t; using u64 = std::uint64_t;
enum { ROWS0, ROWS1, MINE, FLAG, GATE, FLOOD0, FLOOD1, MEMS };
enum { P, K1, W, K2, B, KERNELS };
constexpr u32 LANES = 32, MAXROWS = 64; constexpr std::size_t ARENA = 1ull << 23, NOISE = 1ull << 28;   // 65,536 lines of rows
struct Args { CUdeviceptr rows, mine, flag, gate, flood, mark, out; u32 round, heard, met, done, lever, stores, how, seed, zero, dry; };
struct Out { u64 lines, heardOld, ownOld, odd, early, timeouts, cycles, sm, phase[6][2]; };
struct Row { std::string name, trigger, k2, maps; int how[KERNELS], wide, wearly, pfirst, home; u32 lever[2], stores[2], launches; };
struct Side { CUdevice dev; CUcontext ctx; CUmodule mod; int sms; void use() const { CUDA(cuCtxSetCurrent(ctx)); } };

int main(int argc, char** argv) {
    if (argc != 6) { std::cerr << "harness CUBIN PLAN GPU0 GPU1 SEED\n"; return 2; }
    std::vector<Row> rows; std::ifstream plan(argv[2]); std::string text;
    while (std::getline(plan, text)) {
        std::istringstream in(text); Row r;
        if (in >> r.name) {
            in >> r.trigger >> r.k2; for (int& h : r.how) in >> h;
            if (!(in >> r.wide >> r.wearly >> r.pfirst >> r.home >> r.maps >> r.lever[0] >> r.stores[0] >> r.lever[1] >> r.stores[1] >> r.launches)) { std::cerr << "bad plan: " << text << '\n'; return 2; }
        }
        rows.push_back(r);
    }
    CUDA(cuInit(0)); const u32 seed = std::atoi(argv[5]); Side s[2];
    for (int g = 0; g < 2; ++g) {
        CUDA(cuDeviceGet(&s[g].dev, std::atoi(argv[3 + g]))); CUDA(cuDevicePrimaryCtxRetain(&s[g].ctx, s[g].dev)); s[g].use(); CUDA(cuModuleLoad(&s[g].mod, argv[1]));
        CUDA(cuDeviceGetAttribute(&s[g].sms, CU_DEVICE_ATTRIBUTE_MULTIPROCESSOR_COUNT, s[g].dev));
    }
    if (s[0].sms > 256) { std::cerr << "more than 256 SMs\n"; return 2; }
    CUstream stream[3]; CUevent done[3]; const int side[3] = {0, 0, 1};                    // the stream of K1, W, K2; B's; P's
    for (int i = 0; i < 3; ++i) { s[side[i]].use(); CUDA(cuStreamCreate(&stream[i], CU_STREAM_NON_BLOCKING)); CUDA(cuEventCreate(&done[i], CU_EVENT_DISABLE_TIMING)); }
    const u32 outs = 256 * LANES; const std::size_t outBytes = MAXROWS * KERNELS * outs * sizeof(Out); CUdeviceptr out, mark;
    s[0].use(); CUDA(cuMemAlloc(&out, outBytes)); CUDA(cuMemAlloc(&mark, 258 * 128)); CUDA(cuMemsetD8(mark, 0, 258 * 128));
    CUdeviceptr at[2][MEMS];
    for (int m = 0; m < MEMS; ++m) {
        const int home = m == ROWS1 || m == GATE || m == FLOOD1; const std::size_t size = m >= FLOOD0 ? NOISE : ARENA; s[home].use();
        CUmemGenericAllocationHandle h; CUmemAllocationProp p{}; p.type = CU_MEM_ALLOCATION_TYPE_PINNED; p.location = {CU_MEM_LOCATION_TYPE_DEVICE, s[home].dev}; CUDA(cuMemCreate(&h, size, &p, 0));
        for (auto& k : at) {
            CUDA(cuMemAddressReserve(&k[m], size, 0, 0, 0)); CUDA(cuMemMap(k[m], size, 0, h, 0)); CUmemAccessDesc d[2]{};
            for (int i = 0; i < 2; ++i) { d[i].location = {CU_MEM_LOCATION_TYPE_DEVICE, s[i].dev}; d[i].flags = CU_MEM_ACCESS_FLAGS_PROT_READWRITE; }
            CUDA(cuMemSetAccess(k[m], size, d, 2));
        }
        CUDA(cuMemRelease(h)); CUDA(cuMemsetD32(at[0][m], 0, size / 4)); CUDA(cuCtxSynchronize());
    }
    u32 round = 0, met = 0, heard = 0, read = 0, seen[2]{};                                // seen: the last round each home's rows went through
    auto name = [](const Row& r, int k) { return k == P ? std::string("p") : k == K1 ? "h" : k == W ? "w_" + r.trigger : k == K2 ? "k_" + r.k2 : "b"; };
    auto launch = [&](const Row& r, int k, const Args& a) {
        const Side& x = s[k == P]; x.use(); CUfunction f; CUDA(cuModuleGetFunction(&f, x.mod, name(r, k).c_str())); void* args[]{const_cast<Args*>(&a)};
        CUlaunchConfig c{}; c.gridDimX = k == W && !r.wide ? 1 : x.sms; c.gridDimY = c.gridDimZ = c.blockDimY = c.blockDimZ = 1; c.blockDimX = k == P || k == W ? 256 : LANES;
        c.hStream = stream[k == P ? 2 : k == B];
        CUlaunchAttribute early{}; early.id = CU_LAUNCH_ATTRIBUTE_PROGRAMMATIC_STREAM_SERIALIZATION; early.value.programmaticStreamSerializationAllowed = 1;
        if (k == K2 || (k == W && r.wearly)) { c.attrs = &early; c.numAttrs = 1; }
        // One split of the SMs' memory between shared memory and L1 for every kernel: an SM running B would not change it, and K2 would not start.
        CUDA(cuFuncSetAttribute(f, CU_FUNC_ATTRIBUTE_PREFERRED_SHARED_MEMORY_CARVEOUT, 50));
        if (k == K2) { c.sharedMemBytes = 128 + 2 * 32768; CUDA(cuFuncSetAttribute(f, CU_FUNC_ATTRIBUTE_MAX_DYNAMIC_SHARED_SIZE_BYTES, c.sharedMemBytes)); }
        CUDA(cuLaunchKernelEx(&c, f, args, nullptr));
    };
    for (std::size_t first = 0, last; first < rows.size(); first = last + 1) {
        last = first; while (last < rows.size() && !rows[last].name.empty()) ++last;
        if (last - first > MAXROWS) { std::cerr << "group too long\n"; return 2; }
        if (last == first) continue;
        s[0].use(); CUDA(cuMemsetD8(out, 0, outBytes)); CUDA(cuCtxSynchronize());
        // Each kernel once doing nothing: the driver loads code at a kernel's first launch and may then hold back a second kernel.
        Args dry{}; dry.dry = 1;
        for (std::size_t i = first; i < last; ++i) for (int k = 0; k < KERNELS; ++k) { launch(rows[i], k, dry); CUDA(cuCtxSynchronize()); }
        const auto begin = std::chrono::steady_clock::now();
        for (u32 l = 0; l < rows[first].launches; ++l) for (std::size_t i = first; i < last; ++i) {
            const Row& r = rows[i]; const int rm = r.home ? ROWS1 : ROWS0, w = r.maps[0] - 'A', q = r.maps[1] - 'A'; ++round; heard += s[1].sms; read += s[0].sms;
            for (int k = K1; k < KERNELS; ++k) if (r.how[k] > 0 && r.how[k] & 2) met += k == W && !r.wide ? 1 : s[0].sms;
            if (seen[r.home] != round - 1) { s[r.home].use(); CUDA(cuMemsetD32(at[0][rm], round - 1, ARENA / 4)); CUDA(cuCtxSynchronize()); }
            seen[r.home] = round;
            auto go = [&](int k) {
                if (r.how[k] < 0) return;
                const bool peer = k == P; const int v = peer ? w : q;
                launch(r, k, Args{at[v][rm], at[0][MINE], at[v][FLAG], at[0][GATE], at[0][peer && r.home ? FLOOD1 : FLOOD0], mark, out + ((i - first) * KERNELS + k) * outs * sizeof(Out),
                                  round, heard, met, read, r.lever[!peer], r.stores[!peer], u32(r.how[k]), seed * 7919 + round * 2 + peer, 0, 0});
            };
            // K1 polls, so with P launched last K2 is queued before W starts.
            go(B); if (r.pfirst) go(P); go(K1); go(W); go(K2); if (!r.pfirst) go(P);
            for (int e = 0; e < 3; ++e) { s[side[e]].use(); CUDA(cuEventRecord(done[e], stream[e])); }
            const auto deadline = std::chrono::steady_clock::now() + std::chrono::seconds(20);
            for (int e = 0; e < 3; ++e) {
                CUresult rc; s[side[e]].use();
                while ((rc = cuEventQuery(done[e])) == CUDA_ERROR_NOT_READY) if (std::chrono::steady_clock::now() > deadline) { std::cerr << "WATCHDOG " << r.name << " stream " << e << '\n'; std::_Exit(124); }
                CUDA(rc);
            }
        }
        const double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - begin).count();
        std::vector<Out> all((last - first) * KERNELS * outs);
        s[0].use(); CUDA(cuMemcpyDtoH(all.data(), out, all.size() * sizeof(Out)));
        for (std::size_t i = first; i < last; ++i) {
            const Row& r = rows[i]; Out t[KERNELS]{};
            for (int k = 0; k < KERNELS; ++k) for (u32 c = 0; c < outs; ++c) {
                const Out& x = all[((i - first) * KERNELS + k) * outs + c];
                for (u64 Out::*f : {&Out::lines, &Out::heardOld, &Out::ownOld, &Out::odd, &Out::early, &Out::timeouts, &Out::cycles}) t[k].*f += x.*f;
                for (int p = 0; p < 6; ++p) for (int j = 0; j < 2; ++j) t[k].phase[p][j] += x.phase[p][j];
            }
            const Out& o = t[K2];
            std::cout << r.name << " w_" << r.trigger << " k_" << r.k2 << " how="; for (int k = 0; k < KERNELS; ++k) std::cout << (k ? "," : "") << r.how[k];
            std::cout << " wide=" << r.wide << " wearly=" << r.wearly << " home=" << r.home << " maps=" << r.maps << " p=" << r.lever[0] << 'x' << r.stores[0] << " w=" << r.lever[1] << 'x' << r.stores[1] << " launches=" << r.launches
                      << " lines=" << o.lines << " heard_old=" << o.heardOld << " own_old=" << o.ownOld << " odd=" << o.odd << " early_old=" << t[K1].early << ',' << t[W].early << ',' << o.early << ',' << t[B].early << " timeouts=" << t[K1].timeouts + t[W].timeouts + o.timeouts + t[B].timeouts
                      << " waited=" << o.cycles * 8 / std::max<u64>(o.lines, 1) << " keeper=";
            for (int p = 0; p < 6; ++p) std::cout << (p ? "," : "") << t[B].phase[p][1] << '/' << t[B].phase[p][0];
            std::cout << '\n';
        }
        std::cout << "group " << sec << " s\n" << std::endl;
    }
}
