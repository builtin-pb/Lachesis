// harness CUBIN PLAN SEED: one GPU. A plan's line: KERNEL COPIES MAPS AHEAD GAP HOW TRIALS LAUNCHES (probe.cu's Args). The lines
// between two blank ones alternate launch by launch; each line's sums over its launches, and the launches with any copy not fresh.
#include "driver.hpp"
#include <cstdint>
#include <sstream>

using u32 = std::uint32_t; using u64 = std::uint64_t;
struct Args { CUdeviceptr words, stores, slots, flags, noise, out; u32 trials, copies, maps, ahead, gap, seed, how, dry; };
struct Out { u64 copies, fresh, stale, ahead, mixed, torn, split, timeouts, waited, trials, sm; };
struct Row { std::string kernel; u32 copies, maps, ahead, gap, how, trials, launches; Out sum{}; u32 odd = 0, sms = 0; };
constexpr std::size_t REGION = 131072, SLOTS = 256 * 512, FLAGS = 256 * 128, NOISE = 1ull << 28;

int main(int argc, char** argv) {
    if (argc != 4) { std::cerr << "harness CUBIN PLAN SEED\n"; return 2; }
    std::vector<Row> rows; std::ifstream plan(argv[2]); std::string text;
    while (std::getline(plan, text)) {
        std::istringstream in(text); Row r;
        if (in >> r.kernel && !(in >> r.copies >> r.maps >> r.ahead >> r.gap >> r.how >> r.trials >> r.launches)) { std::cerr << "bad plan: " << text << '\n'; return 2; }
        rows.push_back(r);
    }
    Device d; CUmodule mod; CUDA(cuModuleLoad(&mod, argv[1])); const u32 seed = std::atoi(argv[3]);
    const std::size_t POOL = d.sms * 128 * REGION;
    Args a{}; for (auto& [p, n] : {std::pair{&a.words, POOL}, {&a.stores, POOL}, {&a.slots, SLOTS}, {&a.flags, FLAGS}, {&a.noise, NOISE}, {&a.out, 256 * sizeof(Out)}}) { CUDA(cuMemAlloc(p, n)); CUDA(cuMemsetD8(*p, 0, n)); }
    // A map read half edited stays inside the pools only if their addresses share the upper word.
    for (CUdeviceptr* p : {&a.words, &a.stores}) while (*p >> 32 != (*p + POOL - 1) >> 32) { CUDA(cuMemAlloc(p, POOL)); CUDA(cuMemsetD8(*p, 0, POOL)); }
    std::vector<u32> index(POOL / 4); for (std::size_t i = 0; i < index.size(); ++i) index[i] = i + 1;
    CUDA(cuMemcpyHtoD(a.words, index.data(), POOL));
    CUtensorMap maps[2][2];
    for (int op = 0; op < 2; ++op) for (int shape = 0; shape < 2; ++shape) {
        const bool tall = shape; cuuint64_t dim[3]{32, tall ? 64u : 4u, tall ? 8u : 128u}, stride[2]{128, tall ? 16384u : 1024u}; cuuint32_t box[3]{32, tall ? 64u : 4u, 1}, step[3]{1, 1, 1};
        CUDA(cuTensorMapEncodeTiled(&maps[op][shape], CU_TENSOR_MAP_DATA_TYPE_UINT32, 3, reinterpret_cast<void*>(op ? a.stores : a.words), dim, stride, box, step, CU_TENSOR_MAP_INTERLEAVE_NONE,
                                    CU_TENSOR_MAP_SWIZZLE_NONE, CU_TENSOR_MAP_L2_PROMOTION_NONE, CU_TENSOR_MAP_FLOAT_OOB_FILL_NONE));
    }
    u32 count = 0;
    auto launch = [&](const Row& r, bool dry) {
        CUfunction f; CUDA(cuModuleGetFunction(&f, mod, r.kernel.c_str())); const bool store = r.kernel[0] == 's';  // lt, lT, st, sT: load or store, 4 rows or 64
        if (!dry && store) CUDA(cuMemsetD8(a.stores, 0, POOL));
        CUDA(cuMemsetD8(a.flags, 0, FLAGS)); CUDA(cuMemsetD8(a.out, 0, 256 * sizeof(Out))); CUDA(cuCtxSynchronize());
        Args x = a; x.trials = r.trials; x.copies = r.copies; x.maps = r.maps; x.ahead = r.ahead; x.gap = r.gap; x.how = r.how; x.seed = seed * 7919 + ++count; x.dry = dry;
        void* args[]{&x, &maps[store][r.kernel[1] == 'T']}; CUlaunchConfig c{}; c.gridDimX = d.sms; c.gridDimY = c.gridDimZ = c.blockDimY = c.blockDimZ = 1; c.blockDimX = 128; c.hStream = d.stream; c.sharedMemBytes = 144384;
        CUDA(cuFuncSetAttribute(f, CU_FUNC_ATTRIBUTE_MAX_DYNAMIC_SHARED_SIZE_BYTES, c.sharedMemBytes));
        CUDA(cuLaunchKernelEx(&c, f, args, nullptr)); CUDA(cuEventRecord(d.done, d.stream)); CUresult rc;
        const auto end = std::chrono::steady_clock::now() + std::chrono::seconds(30);
        while ((rc = cuEventQuery(d.done)) == CUDA_ERROR_NOT_READY) if (std::chrono::steady_clock::now() > end) { std::cerr << "WATCHDOG " << r.kernel << '\n'; std::_Exit(124); }
        if (rc != CUDA_SUCCESS) std::cerr << "in " << r.kernel << '\n';
        CUDA(rc);
    };
    for (std::size_t first = 0, last; first < rows.size(); first = last + 1) {
        last = first; while (last < rows.size() && !rows[last].kernel.empty()) ++last;
        if (last == first) continue;
        for (std::size_t i = first; i < last; ++i) launch(rows[i], true);
        const auto begin = std::chrono::steady_clock::now();
        for (u32 l = 0; l < rows[first].launches; ++l) for (std::size_t i = first; i < last; ++i) {
            Row& r = rows[i]; launch(r, false); std::vector<Out> out(256); CUDA(cuMemcpyDtoH(out.data(), a.out, out.size() * sizeof(Out)));
            Out t{}; u32 sms = 0; for (const Out& o : out) { for (u64 Out::*f : {&Out::copies, &Out::fresh, &Out::stale, &Out::ahead, &Out::mixed, &Out::torn, &Out::split, &Out::timeouts, &Out::waited, &Out::trials}) t.*f += o.*f; sms += o.copies != 0; }
            for (u64 Out::*f : {&Out::copies, &Out::fresh, &Out::stale, &Out::ahead, &Out::mixed, &Out::torn, &Out::split, &Out::timeouts, &Out::waited, &Out::trials}) r.sum.*f += t.*f;
            r.odd += t.fresh != t.copies; r.sms = sms;
        }
        for (std::size_t i = first; i < last; ++i) {
            const Row& r = rows[i]; const Out& o = r.sum;
            std::cout << r.kernel << " copies=" << r.copies << " maps=" << r.maps << " bulk_ahead=" << r.ahead << " gap=" << r.gap << " how=" << r.how << " sms=" << r.sms << " launches=" << r.launches << " n=" << o.copies << " fresh=" << o.fresh << " stale=" << o.stale
                      << " ahead=" << o.ahead << " mixed=" << o.mixed << " split=" << o.split << " torn=" << o.torn << " odd_launches=" << r.odd << " timeouts=" << o.timeouts << " waited=" << o.waited / std::max<u64>(o.trials * 4, 1) << '\n';
        }
        std::cout << "group " << std::chrono::duration<double>(std::chrono::steady_clock::now() - begin).count() << " s\n" << std::endl;
    }
}
