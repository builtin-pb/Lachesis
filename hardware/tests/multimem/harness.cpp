// harness CUBIN PLAN SEED: runs probe.cu's rows on every GPU of CUDA_VISIBLE_DEVICES (two to four), from one process. Each GPU's
// memory is mapped at an address of its own; a multicast object binds them all, mapped at one more, the group's.
// Plan: NAME KERNEL READER PRIME LEVER SPIN ORDER LAUNCHES; READER "-": every GPU runs KERNEL. The rows between two blank lines
// alternate launch by launch.
#include "driver.hpp"
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <sstream>

using u32 = std::uint32_t; using u64 = std::uint64_t;
constexpr u32 EPOCHS = 64, LANES = 32, LINE = 128;
constexpr std::size_t REGION = 1ull << 28, ALL = REGION * 4, ARENA = 64ull * EPOCHS * 4096;   // data, flags, gates, traffic
struct Args { CUdeviceptr all, one[4], out; u32 rank, n, round, epochs, prime, lever, spin, seed, order, shift; };
struct Out { u32 checked, stale, odd, timeouts, waited, mid, back, sm; };
struct Gpu { CUdevice dev{}; CUcontext ctx{}; CUmodule mod{}; CUstream stream[2]{}; CUevent done[2]{}; CUdeviceptr own{}, out{}; int shared{}; bool ran[2]{}; };
struct Row { std::string name, first, second; u32 prime, lever, spin, order, launches; u64 sum[7]{}, stale[4]{}, checked[4]{}, cells{}, differ{}, bad{}, lost{}; };
static std::vector<Gpu> gpus; static CUdeviceptr all; static u32 n;
static void use(const Gpu& g) { CUDA(cuCtxSetCurrent(g.ctx)); }

static void launch(Gpu& g, u32 rank, int slot, const std::string& name, Args a, u32 grid, u32 threads, int stream, bool early = false) {
    use(g); CUfunction f; CUDA(cuModuleGetFunction(&f, g.mod, name.c_str()));
    int fixed; CUDA(cuFuncGetAttribute(&fixed, CU_FUNC_ATTRIBUTE_SHARED_SIZE_BYTES, f));
    const int dynamic = name[0] == 'h' || name[0] == 'v' || name[0] == 'a' ? 0 : g.shared - fixed;
    if (dynamic) CUDA(cuFuncSetAttribute(f, CU_FUNC_ATTRIBUTE_MAX_DYNAMIC_SHARED_SIZE_BYTES, dynamic));
    a.rank = rank; a.shift = name[0] == 'l' ? rank << 25 : 0; a.out = g.out + slot * 128 * LANES * sizeof(Out);
    CUlaunchAttribute at{}; at.id = CU_LAUNCH_ATTRIBUTE_PROGRAMMATIC_STREAM_SERIALIZATION; at.value.programmaticStreamSerializationAllowed = 1;
    CUlaunchConfig c{}; c.gridDimX = grid; c.gridDimY = c.gridDimZ = c.blockDimY = c.blockDimZ = 1; c.blockDimX = threads; c.sharedMemBytes = dynamic;
    c.hStream = g.stream[stream]; c.attrs = &at; c.numAttrs = early;
    void* args[]{&a}; CUDA(cuLaunchKernelEx(&c, f, args, nullptr)); CUDA(cuEventRecord(g.done[stream], g.stream[stream])); g.ran[stream] = true;
}
static void finish(const std::string& what) {
    const auto deadline = std::chrono::steady_clock::now() + std::chrono::seconds(20);
    for (auto& g : gpus) for (int s : {0, 1}) if (g.ran[s]) {
        CUresult rc; while ((rc = cuEventQuery(g.done[s])) == CUDA_ERROR_NOT_READY)
            if (std::chrono::steady_clock::now() > deadline) { std::cerr << "WATCHDOG " << what << '\n'; std::_Exit(124); }
        if (rc) std::cerr << what << '\n';
        CUDA(rc); g.ran[s] = false;
    }
}
static void fill(CUdeviceptr offset, u32 v, std::size_t bytes) { for (auto& g : gpus) { use(g); CUDA(cuMemsetD32(g.own + offset, v, bytes / 4)); } }

static void run(Row& r, u32 round, u32 seed) {
    const char kind = r.first[0]; const bool steps = r.first.rfind("w_steps", 0) == 0, both = r.second != "-";
    fill(0, kind == 'a' || kind == 'f' || steps ? 0 : round - 1, kind == 'l' ? REGION / 2 : ARENA); fill(REGION, round - 1, ARENA); fill(2 * REGION, 0, ARENA / 32);
    for (auto& g : gpus) { use(g); CUDA(cuMemsetD8(g.out, 0, 2 * 128 * LANES * sizeof(Out))); CUDA(cuCtxSynchronize()); }
    Args a{}; a.all = all; for (u32 k = 0; k < 4; ++k) a.one[k] = gpus[k % n].own;
    a.n = n; a.round = round; a.epochs = EPOCHS; a.prime = r.prime; a.lever = r.lever; a.spin = r.spin; a.order = r.order; a.seed = seed * 7919 + round;
    const u32 threads = 256;
    if (kind == 'v') {                                    // rounding depends on the order: 2^24, 1 and -2^24, or a tie that one more bit breaks
        for (u32 k = 0; k < n; ++k) for (u32 i = 0; i < LANES; ++i) {
            u32 s = seed * 1000003 + k * 977 + i * 31; auto next = [&] { s ^= s << 13; s ^= s >> 17; s ^= s << 5; return s; }; for (int j = 0; j < 8; ++j) next();
            const float x = std::ldexp(float(int(next() % 20001) - 10000), int(next() % 40) - 20); u32 bits; std::memcpy(&bits, &x, 4);
            const u32 b = bits >> 16, two = b << 16 | b; const double d = std::ldexp(double(int(next() % 2000001) - 1000000), int(next() % 80) - 40); u64 db; std::memcpy(&db, &d, 8);
            u32 line[12]{bits, 0, 0, 0, two, 0, 0, 0, u32(db), u32(db >> 32), 0, 0}; use(gpus[k]); CUDA(cuMemcpyHtoD(gpus[k].own + i * LINE, line, sizeof line));
            std::printf("in %u %u %08x %04x %016llx\n", i, k, bits, b, (unsigned long long)db);
        }
        for (auto& g : gpus) { use(g); CUDA(cuCtxSynchronize()); }
    }
    for (u32 k = 0; k < n; ++k) {
        auto& g = gpus[k];
        if (kind == 'h') { launch(g, k, 1, r.first, a, 64, threads, 0); launch(g, k, 0, r.second, a, 64, threads, 0, true); }
        else if (both) { if (k == 0) launch(g, k, 1, r.first, a, 64, threads, 1); launch(g, k, 0, r.second, a, 64, threads, 0); }
        else launch(g, k, 0, r.first, a, kind == 'l' || kind == 's' || kind == 'f' || kind == 'a' ? 64 : 1, threads, 0);
    }
    finish(r.name);
    static std::vector<Out> o(2 * 128 * LANES);
    for (u32 k = 0; k < n; ++k) {
        use(gpus[k]); CUDA(cuMemcpyDtoH(o.data(), gpus[k].out, o.size() * sizeof(Out)));
        if (kind == 'v') { auto* w = reinterpret_cast<u32*>(o.data()); for (u32 i = 0; i < LANES; ++i) std::printf("out %u %u %08x %08x %08x %08x%08x\n", i, k, w[i * 8], w[i * 8 + 1], w[i * 8 + 2], w[i * 8 + 5], w[i * 8 + 4]); continue; }
        if (kind == 'a') continue;
        for (std::size_t j = 0; j < o.size(); ++j) {
            const Out& x = o[j]; const u64 v[]{x.checked, x.stale, x.odd, x.timeouts, x.waited, x.mid, x.back}; for (int i = 0; i < 7; ++i) r.sum[i] += v[i];
            r.stale[k] += x.stale; r.checked[k] += x.checked;
        }
    }
    if (kind == 'f' || kind == 'a') {                     // what each memory holds in the end
        const std::size_t lines = kind == 'a' ? 64 : ARENA / LINE; static std::vector<u32> v[4];
        for (u32 k = 0; k < n; ++k) {
            v[k].resize(lines); use(gpus[k]); CUDA_MEMCPY2D c{}; c.srcMemoryType = CU_MEMORYTYPE_DEVICE; c.srcDevice = gpus[k].own; c.srcPitch = LINE;
            c.dstMemoryType = CU_MEMORYTYPE_HOST; c.dstHost = v[k].data(); c.dstPitch = 4; c.WidthInBytes = 4; c.Height = lines; CUDA(cuMemcpy2D(&c));
        }
        for (std::size_t j = 0; j < lines; ++j) { bool d = false; for (u32 k = 1; k < n; ++k) d |= v[k][j] != v[0][j]; ++r.cells; r.differ += d;
            if (kind == 'f' && r.first != "f_race_float") for (u32 k = 0; k < n; ++k) r.bad += v[k][j] - round * 8 >= n; }   // no value of this round
        if (kind == 'a') for (u32 k = 0; k < n; ++k) { u64 total = 0; for (u32 x : v[k]) total += x; r.lost += u64(n) * 64 * threads * EPOCHS - total; r.sum[0] += u64(n) * 64 * threads * EPOCHS; }
    }
}

int main(int argc, char** argv) {
    if (argc != 4) { std::cerr << "harness CUBIN PLAN SEED\n"; return 2; }
    CUDA(cuInit(0)); int count; CUDA(cuDeviceGetCount(&count)); n = std::min(count, 4); gpus.resize(n); const u32 seed = std::atoi(argv[3]);
    for (u32 k = 0; k < n; ++k) {
        auto& g = gpus[k]; CUDA(cuDeviceGet(&g.dev, k)); int ok; CUDA(cuDeviceGetAttribute(&ok, CU_DEVICE_ATTRIBUTE_MULTICAST_SUPPORTED, g.dev));
        CUDA(cuDevicePrimaryCtxRetain(&g.ctx, g.dev)); use(g); CUDA(cuModuleLoad(&g.mod, argv[1]));
        for (int s : {0, 1}) { CUDA(cuStreamCreate(&g.stream[s], CU_STREAM_NON_BLOCKING)); CUDA(cuEventCreate(&g.done[s], CU_EVENT_DISABLE_TIMING)); }
        CUDA(cuDeviceGetAttribute(&g.shared, CU_DEVICE_ATTRIBUTE_MAX_SHARED_MEMORY_PER_BLOCK_OPTIN, g.dev)); CUDA(cuMemAlloc(&g.out, 2 * 128 * LANES * sizeof(Out)));
        std::cout << "gpu " << k << " multicast " << ok << '\n';
    }
    CUmemGenericAllocationHandle group; CUmulticastObjectProp p{}; p.numDevices = n; p.size = ALL; std::size_t grain;
    CUDA(cuMulticastGetGranularity(&grain, &p, CU_MULTICAST_GRANULARITY_RECOMMENDED)); std::cout << "granularity " << grain << '\n';
    CUDA(cuMulticastCreate(&group, &p)); for (auto& g : gpus) CUDA(cuMulticastAddDevice(group, g.dev));
    std::vector<CUmemAccessDesc> access; for (auto& g : gpus) { CUmemAccessDesc d{}; d.location = {CU_MEM_LOCATION_TYPE_DEVICE, g.dev}; d.flags = CU_MEM_ACCESS_FLAGS_PROT_READWRITE; access.push_back(d); }
    for (auto& g : gpus) {
        use(g); CUmemAllocationProp m{}; m.type = CU_MEM_ALLOCATION_TYPE_PINNED; m.location = {CU_MEM_LOCATION_TYPE_DEVICE, g.dev};
        CUmemGenericAllocationHandle h; CUDA(cuMemCreate(&h, ALL, &m, 0)); CUDA(cuMemAddressReserve(&g.own, ALL, grain, 0, 0));
        CUDA(cuMemMap(g.own, ALL, 0, h, 0)); CUDA(cuMemSetAccess(g.own, ALL, access.data(), n)); CUDA(cuMulticastBindMem(group, 0, h, 0, ALL, 0));
    }
    CUDA(cuMemAddressReserve(&all, ALL, grain, 0, 0)); CUDA(cuMemMap(all, ALL, 0, group, 0)); CUDA(cuMemSetAccess(all, ALL, access.data(), n));
    std::cout << std::hex << "group " << all; for (auto& g : gpus) std::cout << " own " << g.own; std::cout << std::dec << std::endl;
    std::vector<Row> rows; std::ifstream plan(argv[2]); std::string text;
    while (std::getline(plan, text)) {
        if (!text.empty() && text[0] == '#') continue;
        std::istringstream in(text); Row r{};
        if (in >> r.name && !(in >> r.first >> r.second >> r.prime >> r.lever >> r.spin >> r.order >> r.launches)) { std::cerr << "bad plan: " << text << '\n'; return 2; }
        rows.push_back(r);
    }
    u32 round = 1000;
    for (std::size_t first = 0, last; first < rows.size(); first = last + 1) {
        last = first; while (last < rows.size() && !rows[last].name.empty()) ++last;
        if (last == first) continue;
        const auto begin = std::chrono::steady_clock::now();
        for (std::size_t i = first; i < last; ++i) if (rows[i].first[0] != 'v') { Row warm = rows[i]; run(warm, ++round, seed); }   // a kernel's first launch loads its code
        for (u32 l = 0; l < rows[first].launches; ++l) for (std::size_t i = first; i < last; ++i) run(rows[i], ++round, seed);
        for (std::size_t i = first; i < last; ++i) {
            const Row& r = rows[i]; std::cout << r.name << ' ' << r.first << ' ' << r.second << " prime=" << r.prime << " lever=" << r.lever << " spin=" << r.spin << " order=" << r.order;
            const char* key[]{"checked", "stale", "odd", "timeouts", "waited", "mid", "back"}; for (int k = 0; k < 7; ++k) std::cout << ' ' << key[k] << '=' << r.sum[k];
            std::cout << " stale_by_gpu="; for (u32 k = 0; k < n; ++k) std::cout << (k ? "/" : "") << r.stale[k];
            if (r.cells) std::cout << " cells=" << r.cells << " differ=" << r.differ << " bad=" << r.bad << " lost=" << r.lost;
            std::cout << std::endl;
        }
        std::cout << "group " << std::chrono::duration<double>(std::chrono::steady_clock::now() - begin).count() << " s\n" << std::endl;
    }
}
