// tensor-refill harness (from ../cta2-pair/harness.cpp, part 3). Read the record T1840 (../../b300-2026-12-22/T1840/README.md) first.
// usage: harness trials (probe.cubin chain seconds)...   (one process, since its start takes about 10 s)
//        harness time ROUNDS trials probe.cubin...   (ROUNDS interleaved launches of each cubin, chain 32, timed on the
//        GPU by events; per-trial minimum, 10th percentile and median, and each cubin's median paired ratio to the first)
// Two-CTA clusters, one CTA per SM (a 120 KiB window, checked against the per-SM shared memory). The sources: A holds
// 8 tiles of 128 rows of 64 bf16, B 8 tiles of 64 rows, tile = phase * 2 + destination rank, phase = trial mod 4; every
// element of a tile is one value (kA, kB). Within a rank and a column half, two consecutive phases' values differ in
// the same direction for A and for B, so any mixture of trial t's operands with trial t + 1's gives a wrong cell.
// Launches until `seconds` have passed. A logged wrong value v of trial t at expected e(t): f_next = (v - e(t)) /
// (e(t + 1) - e(t)) estimates the part of the chain that read trial t + 1's operands; in phases 1 and 2, where the
// previous and the next trial lie on opposite sides, the sign says which one leaked (`toward_prev`).
// Exit 1 if a CTA did not report, its rank is not its id's parity, two ranks share an SM, or a CUDA call fails.
#include "driver.hpp"

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <map>
#include <string>

namespace {
constexpr unsigned kLogN = 1024, kThreads = 256, kDynamic = 120 * 1024;
constexpr double kA[4][2] = {{1, 2}, {3, 5}, {7, 11}, {15, 23}};
constexpr double kB[4][2] = {{1, 2}, {3, 4}, {5, 6}, {9, 11}};
using Row = std::array<std::uint32_t, 16>;

std::uint16_t bf16(double v) {
    const float f = float(v);
    std::uint32_t u;
    std::memcpy(&u, &f, 4);
    return std::uint16_t(u >> 16);
}

CUtensorMap encode(CUdeviceptr p, unsigned rows, unsigned boxRows) {
    CUtensorMap m{};
    const cuuint64_t extent[]{64, rows}, pitch[]{128};
    const cuuint32_t box[]{64, boxRows}, strides[]{1, 1};
    CUDA(cuTensorMapEncodeTiled(&m, CU_TENSOR_MAP_DATA_TYPE_BFLOAT16, 2, reinterpret_cast<void*>(p), extent, pitch, box,
                                strides, CU_TENSOR_MAP_INTERLEAVE_NONE, CU_TENSOR_MAP_SWIZZLE_128B,
                                CU_TENSOR_MAP_L2_PROMOTION_L2_128B, CU_TENSOR_MAP_FLOAT_OOB_FILL_NONE));
    return m;
}

// The sources, their maps, the output buffers and the launch configuration, shared by every cubin of a process.
struct Bench {
    const Device gpu;
    const unsigned n;
    const int ctas;
    CUdeviceptr out{}, log{}, srcA{}, srcB{}, expect{};
    CUtensorMap amap{}, bmap{};
    CUlaunchAttribute attr{};
    CUlaunchConfig config{};
    CUevent before{}, after{};
    float e[4][2][2]{};
    std::vector<Row> rows;
    std::vector<std::array<std::uint32_t, 4>> logs;

    explicit Bench(unsigned trials) : n(trials), ctas(gpu.sms / 2 * 2), rows(ctas), logs(std::size_t(ctas) * kLogN) {
        CUDA(cuMemAlloc(&out, 64 * rows.size()));
        CUDA(cuMemAlloc(&log, 16 * logs.size()));
        CUDA(cuMemAlloc(&srcA, 8 * 16384));
        CUDA(cuMemAlloc(&srcB, 8 * 8192));
        CUDA(cuMemAlloc(&expect, sizeof e));
        for (int p = 0; p < 4; ++p)
            for (int r = 0; r < 2; ++r) {
                CUDA(cuMemsetD16(srcA + (p * 2 + r) * 16384, bf16(kA[p][r]), 8192));
                CUDA(cuMemsetD16(srcB + (p * 2 + r) * 8192, bf16(kB[p][r]), 4096));
            }
        amap = encode(srcA, 1024, 128);
        bmap = encode(srcB, 512, 64);
        attr.id = CU_LAUNCH_ATTRIBUTE_CLUSTER_DIMENSION;
        attr.value.clusterDim.x = 2;
        attr.value.clusterDim.y = attr.value.clusterDim.z = 1;
        config.gridDimX = ctas;
        config.gridDimY = config.gridDimZ = 1;
        config.blockDimX = kThreads;
        config.blockDimY = config.blockDimZ = 1;
        config.sharedMemBytes = kDynamic;
        config.hStream = gpu.stream;
        config.attrs = &attr;
        config.numAttrs = 1;
        CUDA(cuEventCreate(&before, CU_EVENT_DEFAULT));
        CUDA(cuEventCreate(&after, CU_EVENT_DEFAULT));
    }

    CUfunction load(const char* path) const {
        CUfunction f{};
        CUDA(cuModuleGetFunction(&f, loadProbe(path, "/dev/null"), "probe"));
        CUDA(cuFuncSetAttribute(f, CU_FUNC_ATTRIBUTE_MAX_DYNAMIC_SHARED_SIZE_BYTES, kDynamic));
        int perSm{}, reserved{}, statics{};
        CUDA(cuDeviceGetAttribute(&perSm, CU_DEVICE_ATTRIBUTE_MAX_SHARED_MEMORY_PER_MULTIPROCESSOR, gpu.dev));
        CUDA(cuDeviceGetAttribute(&reserved, CU_DEVICE_ATTRIBUTE_RESERVED_SHARED_MEMORY_PER_BLOCK, gpu.dev));
        CUDA(cuFuncGetAttribute(&statics, CU_FUNC_ATTRIBUTE_SHARED_SIZE_BYTES, f));
        const long c = (long(kDynamic) + statics + 127) / 128 * 128 + reserved;
        if (2 * c <= perSm) {
            std::cerr << "the window does not give one CTA per SM\n";
            std::exit(2);
        }
        return f;
    }

    void setExpected(unsigned chain) {
        for (int p = 0; p < 4; ++p)
            for (int r = 0; r < 2; ++r)
                for (int h = 0; h < 2; ++h) e[p][r][h] = float(16.0 * chain * kA[p][r] * kB[p][h]);
        CUDA(cuMemcpyHtoD(expect, e, sizeof e));
    }

    // One launch; its GPU time in ns. Exits if a CTA did not report or has not its id's parity as its rank.
    double launch(CUfunction f) {
        CUDA(cuMemsetD32Async(out, 0, 16 * rows.size(), gpu.stream));
        CUDA(cuMemsetD32Async(log, 0, 4 * logs.size(), gpu.stream));
        unsigned nn = n;
        void* args[]{&out, &log, &expect, &nn, &amap, &bmap};
        CUDA(cuEventRecord(before, gpu.stream));
        CUDA(cuLaunchKernelEx(&config, f, args, nullptr));
        CUDA(cuEventRecord(after, gpu.stream));
        gpu.wait();
        float ms{};
        CUDA(cuEventElapsedTime(&ms, before, after));
        CUDA(cuMemcpyDtoH(rows.data(), out, 64 * rows.size()));
        for (int k = 0; k < ctas; ++k)
            if (rows[k][2] != n || rows[k][4] != unsigned(k & 1)) {
                std::cerr << "CTA " << k << " did not report, or its rank is not " << (k & 1) << '\n';
                std::exit(1);
            }
        return ms * 1e6;
    }
};

int run(Bench& b, const char* path, unsigned chain, int seconds) {
    const CUfunction probe = b.load(path);
    b.setExpected(chain);
    const auto& e = b.e;
    std::printf("ctas=%d clusters=%d trials_per_launch=%u chain=%u seconds=%d\n", b.ctas, b.ctas / 2, b.n, chain, seconds);
    std::uint64_t cells[2]{}, wrong[2]{}, launches = 0, sameSm = 0, badPos = 0;
    std::uint64_t hist[2][13]{}, prev[2]{}, next[2]{}, both[2][2]{}, logged[2][2]{};
    std::map<std::array<int, 5>, std::uint64_t> values;  // phase, rank, column half, expected, value
    double busy = 0;
    const auto start = std::chrono::steady_clock::now();
    while (std::chrono::steady_clock::now() - start < std::chrono::seconds(seconds)) {
        busy += b.launch(probe);
        ++launches;
        bool any = false;
        for (int k = 0; k < b.ctas; ++k) {
            const Row& r = b.rows[k];
            if (k & 1) sameSm += r[3] == b.rows[k - 1][3];
            cells[k & 1] += r[0];
            wrong[k & 1] += r[1];
            any |= r[1] != 0;
        }
        if (!any) continue;
        CUDA(cuMemcpyDtoH(b.logs.data(), b.log, 16 * b.logs.size()));
        for (int k = 0; k < b.ctas; ++k) {
            const int rk = k & 1;
            for (unsigned i = 0; i < std::min(b.rows[k][5], kLogN); ++i) {
                const auto& g = b.logs[std::size_t(k) * kLogN + i];
                const int p = g[0] & 3, q = (p + 1) & 3, h = g[1] >> 17 & 1;
                float v;
                std::memcpy(&v, &g[3], 4);
                badPos += int(g[1] >> 8 & 1) != rk;
                // `both`: beyond what a mixture of A's two trials alone, or of B's two alone, can give, so A(rank), which
                // this rank's MMAs read here, and B(column half), read in CTA `half`, both changed inside the chain
                const double e0 = e[p][rk][h], ea = e0 * kA[q][rk] / kA[p][rk], eb = e0 * kB[q][h] / kB[p][h];
                both[rk][h] += p < 3 ? v > ea && v > eb : v < ea && v < eb;
                ++logged[rk][h];
                const double f = (v - e0) / (e[q][rk][h] - e0);
                ++hist[rk][f < 0 ? 0 : f > 1 ? 12 : 1 + std::min(10, int(f * 10))];  // 1..10: [0,1) by tenths, 11: 1
                if (p == 1 || p == 2) ++(f < 0 ? prev : next)[rk];
                ++values[{p, rk, h, int(e0), int(v)}];
            }
        }
    }
    const std::uint64_t units = launches * (b.ctas / 2) * b.n;
    for (int r = 0; r < 2; ++r)
        std::printf("total rank=%d launches=%llu trials=%llu refills=%llu cells=%llu wrong=%llu\n", r,
                    (unsigned long long)launches, (unsigned long long)units,
                    (unsigned long long)(units - launches * (b.ctas / 2)), (unsigned long long)cells[r],
                    (unsigned long long)wrong[r]);
    std::printf("same_sm=%llu ns_per_trial=%.1f\n", (unsigned long long)sameSm, busy / (double(launches) * b.n));
    for (int r = 0; r < 2; ++r) {
        if (!wrong[r]) continue;
        std::printf("log rank=%d both_operands: half0 %llu of %llu, half1 %llu of %llu; phases 1-2: toward_prev=%llu "
                    "toward_next=%llu; f_next histogram <0, 0-1 by tenths, =1, >1:", r, (unsigned long long)both[r][0],
                    (unsigned long long)logged[r][0], (unsigned long long)both[r][1], (unsigned long long)logged[r][1],
                    (unsigned long long)prev[r], (unsigned long long)next[r]);
        for (auto x : hist[r]) std::printf(" %llu", (unsigned long long)x);
        std::printf("\n");
    }
    std::vector<std::pair<std::uint64_t, std::array<int, 5>>> top;
    for (const auto& [s, k] : values) top.push_back({k, s});
    std::sort(top.rbegin(), top.rend());
    for (std::size_t i = 0; i < std::min<std::size_t>(top.size(), 6); ++i) {
        const auto& [c, v] = top[i];
        std::printf("log phase=%d rank=%d half=%d expected=%d value=%d chunks=%llu\n", v[0], v[1], v[2], v[3], v[4],
                    (unsigned long long)c);
    }
    if (badPos) std::printf("log_rank_mismatch=%llu\n", (unsigned long long)badPos);
    return sameSm ? 1 : 0;
}

int timed(Bench& b, unsigned rounds, char** paths, int count) {
    std::vector<CUfunction> f;
    for (int i = 0; i < count; ++i) f.push_back(b.load(paths[i]));
    b.setExpected(32);
    std::vector<std::vector<double>> t(count), ratio(count);
    for (int i = 0; i < count; ++i) b.launch(f[i]);
    for (unsigned r = 0; r < rounds; ++r) {
        std::vector<double> x(count);
        for (int i = 0; i < count; ++i) {
            const int k = (i + r) % count;  // rotate the order
            x[k] = b.launch(f[k]) / b.n;
        }
        for (int i = 0; i < count; ++i) {
            t[i].push_back(x[i]);
            ratio[i].push_back(x[i] / x[0]);
        }
    }
    for (int i = 0; i < count; ++i) {
        std::sort(t[i].begin(), t[i].end());
        std::sort(ratio[i].begin(), ratio[i].end());
        std::printf("time %s rounds=%u ns_per_trial min=%.1f p10=%.1f median=%.1f ratio_to_first median=%.4f\n", paths[i],
                    rounds, t[i][0], t[i][rounds / 10], t[i][rounds / 2], ratio[i][rounds / 2]);
    }
    return 0;
}
}  // namespace

int main(int argc, char** argv) {
    std::setvbuf(stdout, nullptr, _IOLBF, 0);
    if (argc > 4 && std::string(argv[1]) == "time") {
        Bench b(std::stoul(argv[3]));
        return timed(b, std::stoul(argv[2]), argv + 4, argc - 4);
    }
    if (argc < 5 || (argc - 2) % 3) {
        std::cerr << "usage: harness trials (probe.cubin chain seconds)... | harness time rounds trials probe.cubin...\n";
        return 2;
    }
    Bench b(std::stoul(argv[1]));
    int status = 0;
    for (int i = 2; i < argc; i += 3) {
        std::printf("\n== %s ==\n", argv[i]);
        const int rc = run(b, argv[i], std::stoul(argv[i + 1]), std::stoi(argv[i + 2]));
        std::printf("row_exit=%d\n", rc);
        status |= rc;
    }
    return status;
}
