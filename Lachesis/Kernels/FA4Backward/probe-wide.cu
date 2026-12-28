// B300. Dense paired kind::f16, shared M-major A, K=16, FP32 D.
// PTX S:38734-52,42516-34,42588-92,42958-80,43050-56. M counts the pair.
// Group = (M,N,A swizzle,B swizzle). A cluster tests one of the 32 cases.
// Case bits 4..0 select BF16, N-major B, issuer 1, D+64, accumulate.
// Compare all allocated cells, including those the instruction must leave alone.
#include <cstdio>
#include <cuda_runtime.h>
#include <cuda_bf16.h>

constexpr unsigned cases = 32, lanes = 128, cols = 512;
constexpr unsigned a0 = 1024, b0 = a0 + 4096, endB = b0 + 16384;
constexpr unsigned sharedBytes = 128 * 1024;  // one resident block per SM
using U64 = unsigned long long;

struct Mode {
    unsigned m, n, wa, wb;
};

__device__ void meet() {
    asm volatile("barrier.cluster.arrive.release; barrier.cluster.wait.acquire;" ::: "memory");
}

// Model/Step.lean Desc.of and Desc.address, e=2. Pattern starts are 1024-aligned
// (base offset zero). S:39513-25,39559-68,39586-39640,39954-40003.
// MN: each panel spans 16 K positions. K-major: each swizzled row spans w bytes.
__device__ U64 descriptor(unsigned start, unsigned w, bool mn) {
    unsigned leading = !w ? 128 : mn ? 16*w : 16;
    unsigned stride = !w ? 256 : 8*w;
    unsigned code = !w ? 0 : w == 32 ? 6 : w == 64 ? 4 : 2;
    return ((start & 0x3ffffu) >> 4) | (U64(leading/16) << 16) |
           (U64(stride/16) << 32) | (1ull << 46) | (U64(code) << 61);
}

__device__ unsigned offset(unsigned r, unsigned k, unsigned w, bool mn) {
    if (!w) {
        // Two 8x8 panels per eight rows, interleaved in the specified direction.
        unsigned i = mn ? k : r, j = mn ? r : k;
        return 256*(r/8) + 128*(k/8) + 16*(i%8) + 2*(j%8);
    }
    unsigned x = mn ? (2*r/w*16 + k)*w + 2*r%w : r*w + 2*k;
    return x ^ (16*((x/128) % (w/16)));
}

__device__ unsigned short bits(float x, bool bf) {
    return bf ? __bfloat16_as_ushort(__float2bfloat16(x)) : __half_as_ushort(__float2half_rn(x));
}

// All 16 K positions contribute. At k=2p the product is (i+1)(p+1),
// at k=2p+1 it is 256(j+1)(p+1). Every input is exact in either format.
// Hence sum = 36((i+1)+256(j+1)). With the seed the largest sum is < 2^23.
// All terms are integers in the Blackwell window (Numerics.blackwell, F=25).
__device__ void fill(unsigned char *buf, unsigned rows, unsigned rank, unsigned w,
                     bool mn, bool isA, bool bf) {
    for (unsigned e = threadIdx.x; e < rows*16; e += lanes) {
        unsigned r = e/16, k = e%16, p = k/2, v = rank*rows + r + 1;
        float x;
        if (isA) x = k%2 ? (p+1)*(256u >> p) : v << p;
        else     x = k%2 ? v << p : float(p+1) / float(1u << p);
        *reinterpret_cast<unsigned short*>(buf + offset(r,k,w,mn)) = bits(x,bf);
    }
}

__host__ __device__ unsigned seed(unsigned rank, unsigned lane, unsigned col) {
    return (1u << 22) + (rank*lanes + lane)*cols + col;
}

__global__ void __cluster_dims__(2,1,1) probe(Mode g, float *out) {
    extern __shared__ __align__(1024) unsigned char buf[];
    unsigned t = threadIdx.x, mode, rank;
    // The rank in S:41076-83 selects the A and B halves and the issuer.
    asm("mov.u32 %0, %%clusterid.x; mov.u32 %1, %%cluster_ctarank;"
        : "=r"(mode), "=r"(rank));
    bool bf = mode & 16, transB = mode & 8;
    unsigned bar = __cvta_generic_to_shared(buf);
    meet();  // S:41554-55
    if (t < 32) {
        asm volatile("tcgen05.alloc.cta_group::2.sync.aligned.shared::cta.b32 [%0], 512;"
                     "tcgen05.relinquish_alloc_permit.cta_group::2.sync.aligned;"
                     :: "r"(bar+8) : "memory");
    }
    asm volatile("tcgen05.fence::before_thread_sync;" ::: "memory");
    __syncthreads();
    asm volatile("tcgen05.fence::after_thread_sync;" ::: "memory");
    unsigned base = *reinterpret_cast<unsigned*>(buf+8);
    unsigned quarter = base + ((t & 96u) << 16);
    if (t == 0) {
        asm volatile("mbarrier.init.shared::cta.b64 [%0], 1;"
                     "fence.mbarrier_init.release.cluster;" :: "r"(bar) : "memory");
    }
    // Give gaps in swizzled tiles a known 1/4, then write the logical operands.
    for (unsigned e = a0 + 2*t; e < endB; e += 2*lanes)
        *reinterpret_cast<unsigned short*>(buf+e) = bits(0.25f,bf);
    __syncthreads();
    fill(buf+a0,g.m/2,rank,g.wa,true,true,bf);
    fill(buf+b0,g.n/2,rank,g.wb,transB,false,bf);
    asm volatile("fence.proxy.async.shared::cta;" ::: "memory");

    for (unsigned c = 0; c < cols; c += 8) {
        unsigned x[8];
        for (unsigned q = 0; q < 8; ++q) x[q] = __float_as_uint(float(seed(rank,t,c+q)));
        asm volatile("tcgen05.st.sync.aligned.32x32b.x8.b32 [%0], {%1,%2,%3,%4,%5,%6,%7,%8};"
                     :: "r"(quarter+c),"r"(x[0]),"r"(x[1]),"r"(x[2]),"r"(x[3]),
                        "r"(x[4]),"r"(x[5]),"r"(x[6]),"r"(x[7]) : "memory");
    }
    asm volatile("tcgen05.wait::st.sync.aligned; tcgen05.fence::before_thread_sync;" ::: "memory");
    meet();
    if (rank == ((mode >> 2) & 1) && t == 0) {
        // Table 51, Model/Step.lean IDesc.of. Both operands have the same type.
        unsigned id = (g.m/16 << 24) | (g.n/8 << 17) | (unsigned(transB) << 16) |
                      (1u << 15) | (unsigned(bf) << 10) | (unsigned(bf) << 7) | (1u << 4);
        unsigned d = base + ((mode & 2) ? 64 : 0);
        U64 a = descriptor(bar+a0,g.wa,true), b = descriptor(bar+b0,g.wb,transB);
        asm volatile("tcgen05.fence::after_thread_sync;"
                     "{ .reg .pred p; setp.ne.u32 p, %4, 0;"
                     "tcgen05.mma.cta_group::2.kind::f16.collector::a::discard [%0], %1, %2, %3,"
                     "{%5,%5,%5,%5,%5,%5,%5,%5}, p; }"
                     "tcgen05.commit.cta_group::2.mbarrier::arrive::one.shared::cluster.multicast::cluster.b64 [%6], %7;"
                     :: "r"(d),"l"(a),"l"(b),"r"(id),"r"(mode & 1),"r"(0u),
                        "r"(bar),"h"((unsigned short)3) : "memory");
    }
    unsigned ready;
    do {
        asm volatile("{ .reg .pred p; mbarrier.try_wait.parity.acquire.cluster.shared::cta.b64 p, [%1], 0;"
                     "selp.b32 %0, 1, 0, p; }" : "=r"(ready) : "r"(bar) : "memory");
    } while (!ready);
    __syncwarp();
    asm volatile("tcgen05.fence::after_thread_sync;" ::: "memory");
    for (unsigned c = 0; c < cols; c += 8) {
        unsigned x[8];
        asm volatile("tcgen05.ld.sync.aligned.32x32b.x8.b32 {%0,%1,%2,%3,%4,%5,%6,%7}, [%8];"
                     "tcgen05.wait::ld.sync.aligned;"
                     : "=r"(x[0]),"=r"(x[1]),"=r"(x[2]),"=r"(x[3]),
                       "=r"(x[4]),"=r"(x[5]),"=r"(x[6]),"=r"(x[7])
                     : "r"(quarter+c) : "memory");
        for (unsigned q = 0; q < 8; ++q)
            out[((2*mode + rank)*cols + c+q)*lanes + t] = __uint_as_float(x[q]);
    }
    asm volatile("tcgen05.fence::before_thread_sync;" ::: "memory");
    meet();  // S:41456-65, both ranks have finished all reads
    if (t < 32) {
        asm volatile("tcgen05.fence::after_thread_sync;"
                     "tcgen05.dealloc.cta_group::2.sync.aligned.b32 %0, 512;"
                     :: "r"(base) : "memory");
    }
    meet();
}

// The oracle uses only physical coordinates and the case. Env.sides always
// starts with the even CTA. Env.mmaReads takes M/2 rows from that row's CTA
// and N/2 columns from each CTA, even if the odd CTA issued the product.
static float raw[cases][2][cols][lanes];

static unsigned product(unsigned i, unsigned j) {
    return 36*((i+1) + 256*(j+1));
}

static bool checkGroup(Mode g) {
    unsigned bad = 0, outside = 0, wrongA = 0, wrongB = 0, wrongD = 0, failed = 0;
    const unsigned width = g.m == 128 ? g.n/2 : g.n;
    for (unsigned mode = 0; mode < cases; ++mode) {
        unsigned d = mode & 2 ? 64 : 0;
        for (unsigned rank = 0; rank < 2; ++rank) {
            for (unsigned c = 0; c < cols; ++c) {
                bool live = d <= c && c < d+width;
                for (unsigned lane = 0; lane < lanes; ++lane) {
                    float got = raw[mode][rank][c][lane];
                    unsigned initial = seed(rank,lane,c), want = initial;
                    if (live) {
                        // Inverse of Mma.dAt. Layout B folds the upper half
                        // of N into lanes 64..127. Layout A uses a lane per row.
                        unsigned i = g.m == 128 ? 64*rank + lane%64 : 128*rank + lane;
                        unsigned j = c-d + (g.m == 128 ? (lane/64)*(g.n/2) : 0);
                        unsigned acc = mode & 1 ? initial : 0;
                        unsigned other = j < g.n/2 ? j + g.n/2 : j - g.n/2;
                        want = product(i,j) + acc;
                        // Each wrong interpretation must miss EVERY product.
                        wrongA += got != float(product(i ^ (g.m/2),j) + acc);
                        wrongB += got != float(product(i,other) + acc);
                        wrongD += got != float(product(i,j) + (initial-acc));
                    }
                    if (got != float(want)) {
                        if (!failed) std::printf(" first=(mode=%u rank=%u lane=%u col=%u got=%.9g want=%u)",
                                                 mode,rank,lane,c,got,want);
                        failed |= 1u << mode;
                        if (live) ++bad;
                        else ++outside;
                    }
                }
            }
        }
    }
    unsigned total = cases*g.m*g.n;
    bool ok = !failed && wrongA == total && wrongB == total && wrongD == total;
    std::printf(" products=%u bad=%u outside=%u swapA_miss=%u swapB_miss=%u flipD_miss=%u failed=0x%08x %s\n",
                total,bad,outside,wrongA,wrongB,wrongD,failed,ok ? "PASS" : "FAIL");
    return ok;
}

#define CHECK(call) do { cudaError_t e = (call); if (e != cudaSuccess) { \
    std::printf(" CUDA error in %s (%s)\nFAIL\n", #call, cudaGetErrorString(e)); return 2; } } while (0)

int main() {
    cudaDeviceProp card{};
    CHECK(cudaGetDeviceProperties(&card,0));
    if (card.major != 10 || card.minor != 3) {
        std::printf("Expected sm_103, got %s (sm_%d%d)\nFAIL\n",card.name,card.major,card.minor);
        return 2;
    }
    float *device;
    CHECK(cudaMalloc(&device,sizeof raw));
    CHECK(cudaFuncSetAttribute(probe,cudaFuncAttributeMaxDynamicSharedMemorySize,sharedBytes));
    bool ok = true;
    const unsigned widths[] = {0,32,64,128};
    for (unsigned m = 128; m <= 256; m += 128)
        for (unsigned n = 16; n <= 256; n += 16)
            for (unsigned wa : widths)
                for (unsigned wb : widths) {
                    Mode g{m,n,wa,wb};
                    std::printf("M=%u N=%u swA=%u swB=%u",m,n,wa,wb);
                    std::fflush(stdout);
                    CHECK(cudaMemset(device,0xff,sizeof raw));
                    probe<<<2*cases,lanes,sharedBytes>>>(g,device);
                    CHECK(cudaGetLastError());
                    CHECK(cudaMemcpy(raw,device,sizeof raw,cudaMemcpyDeviceToHost));
                    if (!checkGroup(g)) ok = false;
                }
    CHECK(cudaFree(device));
    std::puts(ok ? "PASS" : "FAIL");
    return ok ? 0 : 1;
}
