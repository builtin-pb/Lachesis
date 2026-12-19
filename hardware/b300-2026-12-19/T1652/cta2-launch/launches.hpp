#pragma once
// T1652's launches of fa4-clc-causal-2cta for hardware/tests/cta2-whole/harness.cpp, which includes
// "../cta2-launch/launches.hpp". The capture's own file (help/cta2-cap) is not on this host and was never committed, so
// this one rebuilds it from the kernel and T1450's record (README "Launches"):
// - Parameters: 30, sizes as the PTX declares them (K:8-37). The PTX reads only P0+0 (seqlen_q), P1+0 (seqlen_k),
//   P4+0 (the LSE pointer, which the harness patches), P4+24 and P4+32 (LSE's head and batch strides in elements,
//   K:7364-7368), the four tensor maps P5-P8 (Q, K, V, O, whose addresses alone it takes), P9 (the softmax scale times
//   log2 e: LSE = (P9 max + lg2 sum) ln 2, K:7374-7376) and P14 (query blocks of 512 rows, a cluster's tile: the tile
//   of cluster x is P14 - 1 - x, K:351, 370-376); every other byte is zero and never read.
// - The tensor maps are the driver's (the harness's TMAPS=driver default), of the geometry the harness gives plus each
//   map's box, read from the kernel's copies (K:435-653, 1734-1750: Q, V and O boxes of 64 x 128, K's 64 x 64,
//   whose bytes T1450's driver maps carry in word 8: 0x4000, 0x2000, 0x4000, 0x4000) and L2 promotion 128 B. The
//   "captured" bytes are zero here, so the harness's differing-words line lists this driver's map words in full.
// - Grid (2 P14, heads, batch), a (2, 1, 1) cluster, 512 threads, 232,448 bytes of dynamic shared memory: T1450's.
#include <cuda.h>

#include <array>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <cstring>

constexpr unsigned kHeadDim = 128;
constexpr double kScale = 0.125;
constexpr const char* kEntry =
    "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_object_at__tensor0000o11101213_"
    "tensor0000o11101213_tensor0000o10111213_None_None_tensor0000o11101213_tensorpt_0";
constexpr unsigned kDynSharedBytes = 232448;
constexpr unsigned kCluster[3]{2, 1, 1};
constexpr unsigned kParams = 30;
constexpr unsigned kParamSize[kParams]{16, 16, 16, 16, 40, 128, 128, 128, 128, 4, 64, 64, 4, 4, 4,
                                       4,  4,  4,  12, 4, 12,  4,   12,  4,   12, 4, 4, 12, 4, 4};
constexpr unsigned kParamBytes = [] {
    unsigned n = 0;
    for (unsigned s : kParamSize) n += s;
    return n;
}();
constexpr unsigned kLseParam = 4;
constexpr unsigned kMapParam[4]{5, 6, 7, 8};

struct CapturedLaunch {
    const char* name;
    unsigned batch, heads, seqlenQ, seqlenK;
    bool exhaustiveRef;
    unsigned grid[3];
    std::size_t bufferAllocBytes[5];  // Q, K, V, O (bf16), LSE (f32)
    unsigned mapBox[4][4];
    CUtensorMapL2promotion mapL2[4];
    unsigned char params[kParamBytes];
};

inline constexpr unsigned paramOffset(unsigned p) {
    unsigned n = 0;
    for (unsigned i = 0; i < p; ++i) n += kParamSize[i];
    return n;
}

inline CapturedLaunch makeLaunch(const char* name, unsigned batch, unsigned heads, unsigned seqlenQ, unsigned seqlenK,
                                 bool exhaustiveRef) {
    CapturedLaunch c{};
    c.name = name;
    c.batch = batch;
    c.heads = heads;
    c.seqlenQ = seqlenQ;
    c.seqlenK = seqlenK;
    c.exhaustiveRef = exhaustiveRef;
    const unsigned mBlocks = (seqlenQ + 511) / 512;
    c.grid[0] = 2 * mBlocks;
    c.grid[1] = heads;
    c.grid[2] = batch;
    const std::size_t rowBytes = std::size_t{heads} * kHeadDim * 2;
    c.bufferAllocBytes[0] = c.bufferAllocBytes[3] = std::size_t{batch} * seqlenQ * rowBytes;
    c.bufferAllocBytes[1] = c.bufferAllocBytes[2] = std::size_t{batch} * seqlenK * rowBytes;
    c.bufferAllocBytes[4] = std::size_t{batch} * heads * seqlenQ * 4;
    const unsigned boxes[4][4]{{64, 128, 1, 1}, {64, 64, 1, 1}, {64, 128, 1, 1}, {64, 128, 1, 1}};
    std::memcpy(c.mapBox, boxes, sizeof boxes);
    for (auto& l2 : c.mapL2) l2 = CU_TENSOR_MAP_L2_PROMOTION_L2_128B;
    const auto put = [&](unsigned param, unsigned at, auto value) {
        std::memcpy(c.params + paramOffset(param) + at, &value, sizeof value);
    };
    put(0, 0, std::int32_t(seqlenQ));
    put(1, 0, std::int32_t(seqlenK));
    put(4, 24, std::int64_t(seqlenQ));
    put(4, 32, std::int64_t(std::int64_t{heads} * seqlenQ));
    put(9, 0, float(kScale * 1.4426950408889634));
    put(14, 0, std::int32_t(mBlocks));
    return c;
}

inline const std::array<CapturedLaunch, 4> kLaunches{
    makeLaunch("witness", 1, 1, 512, 768, true),
    makeLaunch("production", 4, 32, 8192, 8192, false),
    makeLaunch("f4k", 1, 32, 4096, 4096, false),
    makeLaunch("f8k", 1, 16, 8192, 8192, false),
};
