// TMAP-PREFETCH harness (README.md). The module is a cubin, or PTX the driver's JIT compiles (its cubin written to <module>.jit.cubin).
//   harness --list                                    fault rows: name, role, its control and calibration
//   harness fault <module> <row> <param|global>       one fault row, in its own process (a fault ends the context)
//   harness race <module> <launches> <seed> <row>...  race rows, interleaved launch by launch
//   harness warm <module> <iterations>                warm rows
// Each prints `info pid=<id>` first (go.sh finds its Xid lines by it), then its results.
#include "driver.hpp"

#include <unistd.h>

#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <map>
#include <sstream>

namespace {

std::string errorName(CUresult rc) {
    const char* name = nullptr;
    cuGetErrorName(rc, &name);
    return name ? name : "CUDA_ERROR_" + std::to_string(rc);
}
std::string hex(std::uint64_t v) {
    std::ostringstream s;
    s << "0x" << std::hex << v;
    return s.str();
}
[[noreturn]] void finish(const std::string& line, int code) {
    std::cout << line << std::endl;
    std::_Exit(code);
}
// "complete", "fault:<error>", "launch-error:<error>" or "hang" after `seconds`.
std::string await(const Device& gpu, double seconds) {
    CUDA(cuEventRecord(gpu.done, gpu.stream));
    const auto deadline = std::chrono::steady_clock::now() + std::chrono::duration<double>(seconds);
    CUresult rc;
    while ((rc = cuEventQuery(gpu.done)) == CUDA_ERROR_NOT_READY) {
        if (std::chrono::steady_clock::now() >= deadline) return "hang";
        std::this_thread::sleep_for(std::chrono::microseconds(100));
    }
    return rc == CUDA_SUCCESS ? "complete" : "fault:" + errorName(rc);
}
std::string launch(const Device& gpu, CUfunction f, unsigned grid, unsigned dyn, void** args, double seconds) {
    const CUresult rc = cuLaunchKernel(f, grid, 1, 1, 32, 1, 1, dyn, gpu.stream, args, nullptr);
    if (rc != CUDA_SUCCESS) return "launch-error:" + errorName(rc);
    return await(gpu, seconds);
}

// ---------------------------------------------------------------------------------------------------------------------
// Fault rows. Global memory as in tmap-bounds: `edge` maps only the first granule of its two (Edge = the first byte of
// the never-mapped second), `low` only the second (Low = its first, mapped, byte after a never-mapped granule), `twin`
// both (Twin = the boundary between two mapped granules). Every mapped word holds its region's tag plus its offset.
enum Anchor { Edge, Low, Twin };
enum Op { None = 0, Prefetch = 1, Load = 2, TmapPrefetch = 3 };
// A u32 tensor of rank 3 (64, 16, 2) or 4 (64, 16, 2, 1), rows 256 bytes, slices 4 KiB; box (64, 16, 1[, 1]), 4 KiB.
// Geometry In: base at the anchor, box at slice 0. Oob: base at the anchor, box at slice 2 (wholly out of bounds).
// Split: base 4 KiB below the anchor, box at slice 1 (in bounds, at the anchor). Under Edge, Split's base and slice 0 are
// mapped and its box is not; under Low the reverse.
enum Geometry { In, Oob, Split };
struct Row {
    std::string name, role, ctl, cal;
    Op op;
    Anchor anchor;
    Geometry geo;
};
std::vector<Row> rows() {
    return {
        {"pf.twin-in", "ctl", "", "", Prefetch, Twin, In},
        {"pf.twin-oob", "ctl", "", "", Prefetch, Twin, Oob},
        {"pf.twin-split", "ctl", "", "", Prefetch, Twin, Split},
        {"pf.unmapped-in", "q", "pf.twin-in", "ld.unmapped-in", Prefetch, Edge, In},
        {"pf.unmapped-oob", "q", "pf.twin-oob", "ld.unmapped-oob", Prefetch, Edge, Oob},
        {"pf.box-unmapped", "q", "pf.twin-split", "ld.box-unmapped", Prefetch, Edge, Split},
        {"pf.base-unmapped", "q", "pf.twin-split", "", Prefetch, Low, Split},
        {"ld.twin-in", "ctl", "", "", Load, Twin, In},
        {"ld.unmapped-in", "cal", "", "", Load, Edge, In},
        {"ld.unmapped-oob", "cal", "", "", Load, Edge, Oob},
        {"ld.box-unmapped", "cal", "", "", Load, Edge, Split},
        {"ld.base-unmapped", "obs", "", "", Load, Low, Split},
        {"tmapf.mapped", "ctl", "", "", TmapPrefetch, Twin, In},
        {"tmapf.unmapped", "cal", "", "", TmapPrefetch, Edge, In},
    };
}

struct FaultArgs {
    std::uint64_t addr;
    int c[4];
    unsigned bytes;
    unsigned* out;
};

int fault(const std::string& module, const std::string& name, const std::string& kind) {
    // The row's name ends in .3d or .4d (tmapf rows: rank 3).
    const std::string stem = name.size() > 3 ? name.substr(0, name.size() - 3) : name;
    const int rank = name.size() > 3 && name.substr(name.size() - 3) == ".4d" ? 4 : 3;
    const Row* row = nullptr;
    std::vector<Row> all = rows();
    for (const Row& r : all)
        if (r.name == stem) row = &r;
    if (!row || (kind != "param" && kind != "global")) {
        std::cerr << "unknown row or map kind: " << name << ' ' << kind << '\n';
        return 2;
    }
    std::cout << "info pid=" << getpid() << '\n';
    const Device gpu;
    CUmodule mod = loadProbe(module, module + ".jit.cubin");
    auto fn = [&](const std::string& op) {
        CUfunction f{};
        CUDA(cuModuleGetFunction(&f, mod, ("fault_" + kind + "_" + op).c_str()));
        return f;
    };
    const char* opName = row->op == Prefetch ? (rank == 3 ? "pf3" : "pf4")
                         : row->op == Load   ? (rank == 3 ? "ld3" : "ld4")
                         : row->op == TmapPrefetch ? "tmapf"
                                                   : "none";
    CUfunction none = fn("none"), probe = fn(opName);

    CUmemAllocationProp prop{};
    prop.type = CU_MEM_ALLOCATION_TYPE_PINNED;
    prop.location.type = CU_MEM_LOCATION_TYPE_DEVICE;
    prop.location.id = static_cast<int>(gpu.dev);
    std::size_t g{};
    CUDA(cuMemGetAllocationGranularity(&g, &prop, CU_MEM_ALLOC_GRANULARITY_MINIMUM));
    CUdeviceptr edgeR{}, lowR{}, twinR{};
    CUmemGenericAllocationHandle edgeH{}, lowH{}, twinH{};
    CUDA(cuMemAddressReserve(&edgeR, 2 * g, 0, 0, 0));
    CUDA(cuMemAddressReserve(&lowR, 2 * g, 0, 0, 0));
    CUDA(cuMemAddressReserve(&twinR, 2 * g, 0, 0, 0));
    CUDA(cuMemCreate(&edgeH, g, &prop, 0));
    CUDA(cuMemCreate(&lowH, g, &prop, 0));
    CUDA(cuMemCreate(&twinH, 2 * g, &prop, 0));
    CUDA(cuMemMap(edgeR, g, 0, edgeH, 0));
    CUDA(cuMemMap(lowR + g, g, 0, lowH, 0));
    CUDA(cuMemMap(twinR, 2 * g, 0, twinH, 0));
    CUmemAccessDesc access{};
    access.location = prop.location;
    access.flags = CU_MEM_ACCESS_FLAGS_PROT_READWRITE;
    CUDA(cuMemSetAccess(edgeR, g, &access, 1));
    CUDA(cuMemSetAccess(lowR + g, g, &access, 1));
    CUDA(cuMemSetAccess(twinR, 2 * g, &access, 1));
    std::vector<std::uint32_t> edgeImage(g / 4), lowImage(g / 4), twinImage(2 * g / 4);
    for (std::size_t i = 0; i < edgeImage.size(); ++i) edgeImage[i] = 0x10000000u | static_cast<std::uint32_t>(i);
    for (std::size_t i = 0; i < lowImage.size(); ++i) lowImage[i] = 0x30000000u | static_cast<std::uint32_t>(i);
    for (std::size_t i = 0; i < twinImage.size(); ++i) twinImage[i] = 0x20000000u | static_cast<std::uint32_t>(i);
    CUDA(cuMemcpyHtoD(edgeR, edgeImage.data(), g));
    CUDA(cuMemcpyHtoD(lowR + g, lowImage.data(), g));
    CUDA(cuMemcpyHtoD(twinR, twinImage.data(), 2 * g));

    CUdeviceptr out{}, slot{};
    CUDA(cuMemAlloc(&out, 64));
    CUDA(cuMemAlloc(&slot, 128));
    auto encode = [&](std::uint64_t base) {
        CUtensorMap tm{};
        const cuuint64_t dims[]{64, 16, 2, 1}, strides[]{256, 4096, 8192};
        const cuuint32_t box[]{64, 16, 1, 1}, steps[]{1, 1, 1, 1};
        const CUresult rc = cuTensorMapEncodeTiled(&tm, CU_TENSOR_MAP_DATA_TYPE_UINT32, rank, reinterpret_cast<void*>(base),
                                                   dims, strides, box, steps, CU_TENSOR_MAP_INTERLEAVE_NONE,
                                                   CU_TENSOR_MAP_SWIZZLE_NONE, CU_TENSOR_MAP_L2_PROMOTION_NONE,
                                                   CU_TENSOR_MAP_FLOAT_OOB_FILL_NONE);
        if (rc != CUDA_SUCCESS) finish("outcome=encode-rejected:" + errorName(rc), 5);
        return tm;
    };
    // One launch of f with map tm (in .param, or in the global slot) and args a; its outcome.
    auto run = [&](CUfunction f, CUtensorMap& tm, FaultArgs a) {
        CUDA(cuMemcpyHtoD(slot, &tm, sizeof tm));
        CUDA(cuMemsetD32(out, 0, 16));
        CUDA(cuCtxSynchronize());
        CUdeviceptr s = slot;
        void* paramArgs[]{&tm, &a};
        void* globalArgs[]{&s, &a};
        return launch(gpu, f, 1, 8192, kind == "param" ? paramArgs : globalArgs, 4);
    };

    // A first launch without an operation, on a mapped map.
    CUtensorMap healthy = encode(twinR + g);
    FaultArgs a{twinR + g, {0, 0, 0, 0}, 4096, reinterpret_cast<unsigned*>(out)};
    if (const std::string o = run(none, healthy, a); o != "complete") finish("outcome=first-launch-" + o, 3);

    const std::uint64_t anchor = row->anchor == Edge ? edgeR + g : row->anchor == Low ? lowR + g : twinR + g;
    const std::uint64_t base = row->geo == Split ? anchor - 4096 : anchor;
    const int slice = row->geo == In ? 0 : row->geo == Oob ? 2 : 1;
    CUtensorMap tm = encode(base);
    // prefetch.tensormap's operand: the global slot (a live map) in tmapf.mapped, the anchor otherwise.
    a = {row->name == "tmapf.mapped" ? static_cast<std::uint64_t>(slot) : anchor, {0, 0, slice, 0}, 4096,
         reinterpret_cast<unsigned*>(out)};
    std::cout << "info row=" << name << " map=" << kind << " rank=" << rank << " base=" << hex(base) << " box_at=" << hex(base + 4096ull * slice)
              << " anchor=" << hex(anchor) << " granule=" << hex(g) << " op=" << opName << std::endl;
    std::string o = run(probe, tm, a);
    if (o == "complete") {
        // A fault the launch's completion did not report: a synchronize and one more launch.
        CUresult rc = cuCtxSynchronize();
        if (rc == CUDA_SUCCESS) {
            CUtensorMap h = healthy;
            FaultArgs b{twinR + g, {0, 0, 0, 0}, 4096, reinterpret_cast<unsigned*>(out) + 8};
            CUdeviceptr s = slot;
            void* paramArgs[]{&h, &b};
            void* globalArgs[]{&s, &b};
            const std::string after = launch(gpu, none, 1, 0, kind == "param" ? paramArgs : globalArgs, 4);
            if (after != "complete") o = "deferred-" + after;
        } else {
            o = "deferred-fault:" + errorName(rc);
        }
    }
    if (o != "complete") finish("outcome=" + o, o == "hang" ? 124 : 3);
    unsigned res[16]{};
    CUDA(cuMemcpyDtoH(res, out, sizeof res));
    // Every mapped word unchanged (nothing here stores to global memory but the result words).
    std::size_t changed = 0;
    auto compare = [&](CUdeviceptr r, const std::vector<std::uint32_t>& image) {
        std::vector<std::uint32_t> now(image.size());
        CUDA(cuMemcpyDtoH(now.data(), r, image.size() * 4));
        for (std::size_t i = 0; i < now.size(); ++i) changed += now[i] != image[i];
    };
    compare(edgeR, edgeImage);
    compare(lowR + g, lowImage);
    compare(twinR, twinImage);
    std::string check = res[0] == 1 ? "ok" : "not-done";
    if (res[1]) check += ",load-timeout";
    if (changed) check += ",mapped-changed:" + std::to_string(changed);
    if (row->op == Load) {
        // The box's first and last words: their global words in bounds (where mapped), zero out of bounds.
        auto word = [&](std::uint64_t at, bool& known) -> std::uint32_t {
            known = true;
            if (row->geo == Oob) return 0;
            if (at >= edgeR && at < edgeR + g) return edgeImage[(at - edgeR) / 4];
            if (at >= lowR + g && at < lowR + 2 * g) return lowImage[(at - lowR - g) / 4];
            if (at >= twinR && at < twinR + 2 * g) return twinImage[(at - twinR) / 4];
            known = false;
            return 0;
        };
        const std::uint64_t box = base + 4096ull * slice;
        bool k0, k1;
        const std::uint32_t w0 = word(box, k0), w1 = word(box + 4092, k1);
        if ((k0 && res[2] != w0) || (k1 && res[3] != w1)) check = "bad:first=" + hex(res[2]) + ",last=" + hex(res[3]);
        if (!k0 || !k1) check += ",unmapped-reads=" + hex(res[2]) + "," + hex(res[3]);
    }
    finish("outcome=complete check=" + check + (row->role == "cal" ? " note=calibration-completed" : ""), 0);
}

// ---------------------------------------------------------------------------------------------------------------------
// Race and warm rows: a 4D u32 tensor (64, 16, T, P), rows 256 bytes, box (64, 16, 1, 1).
constexpr int kP = 64, kT = 128, kStats = 16;
constexpr unsigned kRaceShared = 120 * 1024;  // one CTA per SM (233,472 bytes per SM)
const char* kStatNames[] = {"trials",      "plain_stale", "tile_stale", "plain_stale_trials", "tile_stale_trials", "plain_zero",
                            "plain_inter", "plain_other", "tile_zero",  "tile_inter",         "tile_other",        "timeouts"};
constexpr int kStatCount = 12;

struct RaceArgs {
    unsigned* data;
    unsigned* sync;
    unsigned* stats;
    int T, P;
    unsigned seed, delay_mask;
    std::uint64_t timeout_ns;
};

struct Tensor {
    CUdeviceptr data{}, flushBuf{}, sink{};
    std::size_t flushWords = (std::size_t(1) << 30) / 4;
    CUtensorMap map{};
    CUfunction flush{};
    Tensor(CUmodule mod) {
        CUDA(cuMemAlloc(&data, std::size_t(kP) * kT * 4096));
        CUDA(cuMemAlloc(&flushBuf, flushWords * 4));
        CUDA(cuMemAlloc(&sink, 64));
        CUDA(cuMemsetD32(flushBuf, 0x01010101u, flushWords));
        const cuuint64_t dims[]{64, 16, kT, kP}, strides[]{256, 4096, 4096ull * kT};
        const cuuint32_t box[]{64, 16, 1, 1}, steps[]{1, 1, 1, 1};
        CUDA(cuTensorMapEncodeTiled(&map, CU_TENSOR_MAP_DATA_TYPE_UINT32, 4, reinterpret_cast<void*>(data), dims, strides, box,
                                    steps, CU_TENSOR_MAP_INTERLEAVE_NONE, CU_TENSOR_MAP_SWIZZLE_NONE,
                                    CU_TENSOR_MAP_L2_PROMOTION_NONE, CU_TENSOR_MAP_FLOAT_OOB_FILL_NONE));
        CUDA(cuModuleGetFunction(&flush, mod, "flush"));
    }
    // Streams 1 GiB, more than L2 holds.
    void flushL2(const Device& gpu) {
        void* args[]{&flushBuf, &flushWords, &sink};
        CUDA(cuLaunchKernel(flush, gpu.sms * 4, 1, 1, 256, 1, 1, 0, gpu.stream, args, nullptr));
    }
};

int race(const std::string& module, int launches, unsigned seed, const std::vector<std::string>& names) {
    std::cout << "info pid=" << getpid() << '\n';
    const Device gpu;
    int l2{};
    CUDA(cuDeviceGetAttribute(&l2, CU_DEVICE_ATTRIBUTE_L2_CACHE_SIZE, gpu.dev));
    std::cout << "info l2_bytes=" << l2 << " pairs=" << kP << " trials_per_launch_pair=" << kT << std::endl;
    CUmodule mod = loadProbe(module, module + ".jit.cubin");
    Tensor ten(mod);
    std::vector<CUfunction> fs;
    for (const std::string& n : names) {
        CUfunction f{};
        CUDA(cuModuleGetFunction(&f, mod, ("race_" + n).c_str()));
        CUDA(cuFuncSetAttribute(f, CU_FUNC_ATTRIBUTE_MAX_DYNAMIC_SHARED_SIZE_BYTES, kRaceShared));
        fs.push_back(f);
    }
    CUdeviceptr sync{}, stats{};
    CUDA(cuMemAlloc(&sync, kP * 64 * 4));
    CUDA(cuMemAlloc(&stats, kP * kStats * 4));
    // Per row: the kernel's statistics, then the end state's bad words and the reader's prefetches.
    std::vector<std::vector<unsigned long long>> total(names.size(), std::vector<unsigned long long>(kStatCount + 2, 0));
    std::vector<std::map<std::pair<unsigned, unsigned>, int>> smPairs(names.size());
    std::vector<unsigned> st(kP * kStats);
    std::vector<unsigned> image(std::size_t(kP) * kT * 1024);
    for (int l = 0; l < launches; ++l) {
        for (std::size_t r = 0; r < names.size(); ++r) {
            CUDA(cuMemsetD32(ten.data, 0, image.size()));
            CUDA(cuMemsetD32(sync, 0, kP * 64));
            CUDA(cuMemsetD32(stats, 0, kP * kStats));
            CUDA(cuCtxSynchronize());
            ten.flushL2(gpu);
            RaceArgs a{reinterpret_cast<unsigned*>(ten.data), reinterpret_cast<unsigned*>(sync), reinterpret_cast<unsigned*>(stats),
                       kT, kP, seed * 7919u + unsigned(l) * 104729u + unsigned(r), 4095u, 200000000ull};
            void* args[]{&ten.map, &a};
            const std::string o = launch(gpu, fs[r], 2 * kP, kRaceShared, args, 30);
            if (o != "complete") finish("outcome=" + names[r] + ":launch" + std::to_string(l) + ":" + o, 3);
            CUDA(cuMemcpyDtoH(st.data(), stats, st.size() * 4));
            bool timeouts = false;
            for (int p = 0; p < kP; ++p) {
                const unsigned* s = &st[kStats * p];
                for (int k = 1; k < kStatCount; ++k) total[r][k] += s[k];
                timeouts |= s[11] != 0;
                smPairs[r][{s[12], s[13]}] += 1;
                total[r][kStatCount + 1] += s[15];
            }
            total[r][0] += static_cast<unsigned long long>(kP) * kT;
            // The end state: every word holds the writer's last value (a stale write-back would leave another).
            if (!timeouts) {
                CUDA(cuMemcpyDtoH(image.data(), ten.data, image.size() * 4));
                for (std::size_t i = 0; i < image.size(); ++i) {
                    const unsigned t = (i / 1024) % kT, w = i % 1024;
                    const unsigned want = ((t + 1) << 13) | (4u << 10) | w;
                    total[r][kStatCount] += image[i] != want;
                }
            }
        }
    }
    for (std::size_t r = 0; r < names.size(); ++r) {
        std::cout << "row=" << names[r] << " launches=" << launches;
        for (int k = 0; k < kStatCount; ++k) std::cout << ' ' << kStatNames[k] << '=' << total[r][k];
        std::cout << " end_state_bad=" << total[r][kStatCount] << " words_per_read=" << total[r][0] * 1024
                  << " prefetches_after_rendezvous=" << total[r][kStatCount + 1] << '\n';
    }
    // The pairs' SM ids (writer, reader) in the first row's launches, and how many pairs share a TPC (SMs 2k, 2k + 1).
    int sameTpc = 0, pairs = 0;
    std::ostringstream ids;
    for (const auto& [sm, n] : smPairs[0]) {
        pairs += n;
        sameTpc += (sm.first / 2 == sm.second / 2) * n;
        ids << ' ' << sm.first << '-' << sm.second << ':' << n;
    }
    std::cout << "info sm_pairs(writer-reader:count)" << ids.str() << "\ninfo same_tpc=" << sameTpc << " of " << pairs << '\n';
    finish("outcome=complete", 0);
}

int warm(const std::string& module, int iterations) {
    std::cout << "info pid=" << getpid() << '\n';
    const Device gpu;
    CUmodule mod = loadProbe(module, module + ".jit.cubin");
    Tensor ten(mod);
    CUDA(cuMemsetD32(ten.data, 0, std::size_t(kP) * kT * 1024));
    const char* modes[] = {"none", "pf", "l2pf", "hot"};
    CUfunction fs[4];
    for (int m = 0; m < 4; ++m) CUDA(cuModuleGetFunction(&fs[m], mod, (std::string("warm_") + modes[m]).c_str()));
    CUdeviceptr out{};
    CUDA(cuMemAlloc(&out, 64));
    std::vector<std::vector<unsigned>> cycles(4);
    for (int i = 0; i < iterations; ++i) {
        for (int m = 0; m < 4; ++m) {
            // Each iteration's box, (0, 0, i mod T, i / T), flushed from L2 before each mode.
            int t = i % kT, p = i / kT;
            CUdeviceptr box = ten.data + (std::size_t(p) * kT + t) * 4096;
            ten.flushL2(gpu);
            void* args[]{&ten.map, &box, &t, &p, &out};
            const std::string o = launch(gpu, fs[m], 1, 0, args, 4);
            if (o != "complete") finish(std::string("outcome=warm_") + modes[m] + ":" + o, 3);
            unsigned r[3];
            CUDA(cuMemcpyDtoH(r, out, sizeof r));
            cycles[m].push_back(r[0]);
            std::cout << "sample i=" << i << " mode=" << modes[m] << " sm=" << r[2] << " cycles=" << r[0] << '\n';
        }
    }
    for (int m = 0; m < 4; ++m) {
        std::vector<unsigned> c = cycles[m];
        std::sort(c.begin(), c.end());
        std::cout << "warm=" << modes[m] << " n=" << c.size() << " cycles_per_32_dependent_cg_loads: min=" << c.front()
                  << " p10=" << c[c.size() / 10] << " median=" << c[c.size() / 2] << " p90=" << c[c.size() * 9 / 10]
                  << " max=" << c.back() << '\n';
    }
    finish("outcome=complete", 0);
}

}  // namespace

int main(int argc, char** argv) {
    const std::string cmd = argc > 1 ? argv[1] : "";
    if (cmd == "--list") {
        for (const Row& r : rows()) {
            const bool ranked = r.op != TmapPrefetch;
            for (const char* rank : {".3d", ".4d"}) {
                if (!ranked && std::string(rank) == ".4d") continue;
                const std::string sfx = ranked ? rank : ".3d";
                std::cout << r.name << sfx << ' ' << r.role;
                if (r.role == "q") std::cout << ' ' << r.ctl + sfx << ' ' << (r.cal.empty() ? "-" : r.cal + sfx);
                std::cout << '\n';
            }
        }
        return 0;
    }
    if (cmd == "fault" && argc == 5) return fault(argv[2], argv[3], argv[4]);
    if (cmd == "race" && argc >= 6) return race(argv[2], std::atoi(argv[3]), std::strtoul(argv[4], nullptr, 10), {argv + 5, argv + argc});
    if (cmd == "warm" && argc == 4) return warm(argv[2], std::atoi(argv[3]));
    std::cerr << "usage: harness --list | fault <module> <row> <param|global> | race <module> <launches> <seed> <row>... | "
                 "warm <module> <iterations>\n";
    return 2;
}
