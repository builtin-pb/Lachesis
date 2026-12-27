// B300, dense M64 K16 BF16 x BF16 -> F32. See run-me.md.
// Each D value labels its own source row and logical column, as in T1544.
// Sweep every K position, including the boundary between TMEM words.
#include <cuda_runtime.h>
#include <bit>
#include <cstdio>
#include <cstdlib>
#include <vector>

constexpr unsigned D = 128, A = 384, words = 128 * 512, bytes = 50176;
enum Form { omitted, literal, chain, ordinary, striped };
constexpr const char *names[] = {"omitted", "zero", "chain", "F", "striped"};

static void check(cudaError_t e) {
    if (e != cudaSuccess) {
        std::fprintf(stderr, "%s\n", cudaGetErrorString(e));
        std::exit(2);
    }
}

__host__ __device__ float old(unsigned t, unsigned lane, unsigned col) {
    // Trials 16-18 include +1 as input D instead of A[0] B[0] when enabled.
    if (t >= 16) return t == 19 ? 0 : 1;
    return -float(65536 + 512*lane + col);
}

__host__ __device__ float inputA(unsigned t, unsigned r, unsigned k, bool acc) {
    if (t < 16) return k == t ? 256*(r+1) : k == (t+1)%16 ? 1 : 0;
    // Cancellation across eight-element chunks, RZ, and raw vs normalized exponents.
    if (k == 0) return t == 19 ? 1.5f : acc ? 0 : 1;
    if (k == 1) return t == 17 ? 0x1p-26f : t == 18 ? 0x1.8p-24f : 0x1p-25f;
    if (k == 15) return t == 19 ? -1.5f : t == 18 ? 0 : -1;
    return 0;
}

__device__ float inputB(unsigned t, unsigned n, unsigned k) {
    if (t < 16) return k == t ? 1 : k == (t+1)%16 ? n+1 : 0;
    return t == 19 && (k == 0 || k == 15) ? 1.5f : 1;
}

__device__ unsigned sw(unsigned x) { return x ^ (16*((x/128)%8)); }
__device__ unsigned bf(float x) { return __float_as_uint(x) >> 16; }

__global__ void probe(unsigned *out, unsigned N, bool ts, bool trans, unsigned acc, Form form) {
    extern __shared__ __align__(1024) unsigned char s[];
    unsigned r = threadIdx.x, t = blockIdx.x;
    unsigned base = __cvta_generic_to_shared(s), done = base + 49152;
    unsigned lane = (r & ~31u) << 16;
    if (r == 0)
        asm volatile("mbarrier.init.shared::cta.b64 [%0], 1;"
                     "fence.mbarrier_init.release.cluster;" :: "r"(done) : "memory");
    if (r < 32)
        asm volatile("tcgen05.alloc.cta_group::1.sync.aligned.shared::cta.b32 [%0], %1;"
                     "tcgen05.relinquish_alloc_permit.cta_group::1.sync.aligned;"
                     :: "r"(done+8), "r"(512u) : "memory");
    auto *b = reinterpret_cast<unsigned short *>(s);
    // Include distinct rows 64..127 even for shared A. A and B each start at a 1 KiB boundary.
    for (unsigned k = 0; k < 16; ++k) {
        b[sw(128*r+2*k)/2] = bf(inputA(t,r,k,acc));
        for (unsigned n = r; n < 256; n += 128) {
            unsigned off = trans ? 8192*(n/64)+128*k+2*(n%64) : 128*n+2*k;
            b[8192+sw(off)/2] = bf(inputB(t,n,k));
        }
    }
    asm volatile("fence.proxy.async.shared::cta;" ::: "memory");
    __syncthreads();
    if (*reinterpret_cast<unsigned *>(s+49160) != 0 || base%1024) asm volatile("trap;");
    asm volatile("tcgen05.fence::after_thread_sync;" ::: "memory");
    // Initialize and later compare all 512 columns, including A and the unused portion of F's span.
    #pragma unroll 1
    for (unsigned c = 0; c < 512; ++c) {
        unsigned x = __float_as_uint(old(t,r,c));
        if (ts && A <= c && c < A+8) {
            unsigned k = 2*(c-A);
            x = bf(inputA(t,r,k,acc)) | bf(inputA(t,r,k+1,acc)) << 16;
        }
        asm volatile("tcgen05.st.sync.aligned.32x32b.x1.b32 [%0], {%1};"
                     "tcgen05.wait::st.sync.aligned;" :: "r"(lane+c), "r"(x) : "memory");
    }
    asm volatile("tcgen05.fence::before_thread_sync;" ::: "memory");
    __syncthreads();
    if (r == 0) {
        asm volatile("tcgen05.fence::after_thread_sync;" ::: "memory");
        unsigned long long a = 0x4000404000010000ull | (base >> 4);
        unsigned long long bdesc = (trans ? 0x4000404002000000ull : 0x4000404000010000ull) |
                                   ((base+16384) >> 4);
        unsigned idesc = 0x04000490u | (N << 14) | (unsigned(trans) << 16);
        // S:40607-40798. Bit 39 enables two alternating masks with opposite first bits.
        unsigned long long mask = (1ull << 39) | (1ull << 32);
        for (int i = 0; i < (form == chain ? 2 : 1); ++i) {
            unsigned en = acc | i;
#define MMA(ws, src, tail) \
    asm volatile("{ .reg .pred p; setp.ne.u32 p, %5, 0;" \
                 "tcgen05.mma" ws ".cta_group::1.kind::f16 [%0], " src ", %3, %4, p" tail "; }" \
                 :: "r"(D), "r"(A), "l"(a), "l"(bdesc), "r"(idesc), "r"(en), "l"(mask) : "memory")
            if (form == ordinary) MMA("", "%2", "");
            else if (ts) {
                if (form == omitted) MMA(".ws", "[%1]", "");
                else if (form == striped) MMA(".ws", "[%1]", ", %6");
                else MMA(".ws", "[%1]", ", 0");
            } else {
                if (form == omitted) MMA(".ws", "%2", "");
                else if (form == striped) MMA(".ws", "%2", ", %6");
                else MMA(".ws", "%2", ", 0");
            }
#undef MMA
        }
        asm volatile("tcgen05.commit.cta_group::1.mbarrier::arrive::one.shared::cluster.b64 [%0];"
                     :: "r"(done) : "memory");
    }
    asm volatile("{ .reg .pred p; again: mbarrier.try_wait.parity.shared::cta.b64 p, [%0], 0;"
                 "@!p bra again; } tcgen05.fence::after_thread_sync;" :: "r"(done) : "memory");
    #pragma unroll 1
    for (unsigned c = 0; c < 512; ++c) {
        unsigned x;
        asm volatile("tcgen05.ld.sync.aligned.32x32b.x1.b32 {%0}, [%1];"
                     "tcgen05.wait::ld.sync.aligned;" : "=r"(x) : "r"(lane+c) : "memory");
        out[t*words+r*512+c] = x;
    }
    asm volatile("tcgen05.fence::before_thread_sync;" ::: "memory");
    __syncthreads();
    if (r < 32)
        asm volatile("tcgen05.dealloc.cta_group::1.sync.aligned.b32 %0, %1;"
                     :: "r"(0u), "r"(512u) : "memory");
}

static unsigned bits(float x) { return std::bit_cast<unsigned>(x); }

static bool run(unsigned *dev, unsigned N, bool ts, bool trans, bool acc, Form form) {
    const unsigned trials = form == literal || form == omitted ? 20 : 1;
    std::vector<unsigned> host(words*trials);
    std::printf("A=%s B=%c N=%u acc=%u form=%s ", ts ? "TMEM" : "SMEM", trans ? 'N' : 'K',
                N, unsigned(acc), names[form]);
    std::fflush(stdout);
    probe<<<trials,128,bytes>>>(dev,N,ts,trans,acc,form);
    check(cudaGetLastError());
    check(cudaMemcpy(host.data(),dev,host.size()*sizeof(unsigned),cudaMemcpyDeviceToHost));
    unsigned bad = 0, guard = 0, edge = 0, layout = 0, halfA = 0, halfB = 0, inputD = 0, mask = 0;
    for (unsigned t = 0; t < trials; ++t)
    for (unsigned l = 0; l < 128; ++l)
    for (unsigned c = 0; c < 512; ++c) {
        unsigned got = host[t*words+l*512+c], want = bits(old(t,l,c));
        unsigned j = c-D, n = j + (l/64)*(N/2), r = ts ? l : l%64;
        bool inE = j < N/2, inF = j < N && l%32 < 16;
        bool inside = form == ordinary ? inF : inE;
        if (ts && A <= c && c < A+8) {
            unsigned k = 2*(c-A);
            want = (bits(inputA(t,l,k,acc)) >> 16) | bits(inputA(t,l,k+1,acc));
        }
        if (t == 0) {
            // Swapping in Layout F changes both active lanes and occupied columns.
            unsigned alt = bits(old(t,l,c));
            if (form == ordinary && inE)
                alt = bits(float(256*(r+1)+n+1));
            if (form != ordinary && inF)
                alt = bits(float(256*(16*(l/32)+l%32+1)+j+1));
            if (inE != inF) layout += got != alt;
        }
        if (inside && t >= 16) {
            // 1 + 2^-25 - 1, 1 + 2^-26 - 1, 1 + 3*2^-25, 2.25 + 2^-25 - 2.25.
            // F24 loses the first residue, F26 keeps the second, RN rounds the third up,
            // and normalizing 1.5*1.5 before choosing the window loses the last.
            constexpr float answers[] = {0x1p-25f, 0, 1, 0x1p-25f};
            want = bits(answers[t-16]);
        } else if (inside && form == ordinary) {
            want = bits(float(256*(16*(l/32)+l%32+1)+j+1));
        } else if (inside) {
            float prior = acc ? old(t,l,c) : 0;
            bool held = j%2 == l/64;
            auto product = [&](unsigned row, unsigned col, bool stripe) {
                return stripe && held ? 0.f : float((form == chain ? 2 : 1)*(256*(row+1)+col+1));
            };
            bool stripe = form == striped;
            float p = product(r,n,stripe);
            want = bits(prior + p);
            if (t == 0) {
                halfA += got != bits(prior + product(ts ? l%64 : l,n,stripe));
                halfB += got != bits(prior + product(r,n^(N/2),stripe));
                inputD += got != bits(old(t,acc ? l^64 : l,c) + p);
                mask += got != bits(prior + product(r,n,!stripe));
            }
        }
        if (got != want) {
            if (bad+edge+guard < 3)
                std::printf("[t%u lane%u col%u want=%08x got=%08x] ", t,l,c,want,got);
            ++(!inside ? guard : t >= 16 ? edge : bad);
        }
    }
    bool ok = !bad && !edge && !guard && layout && (form == ordinary || (halfA && halfB && inputD && mask));
    std::printf("bad=%u edge=%u guard=%u wrongLayout=%u wrongA=%u wrongB=%u wrongD=%u wrongMask=%u %s\n",
                bad,edge,guard,layout,halfA,halfB,inputD,mask,ok ? "PASS" : "FAIL");
    return ok;
}

int main() {
    cudaDeviceProp p{};
    check(cudaGetDeviceProperties(&p,0));
    std::printf("device %s sm_%d%d nvcc %d.%d.%d\n",p.name,p.major,p.minor,
                __CUDACC_VER_MAJOR__,__CUDACC_VER_MINOR__,__CUDACC_VER_BUILD__);
    if (p.major != 10 || p.minor != 3) return 2;
    unsigned *dev;
    check(cudaMalloc(&dev,20*words*sizeof(unsigned)));
    check(cudaFuncSetAttribute(probe,cudaFuncAttributeMaxDynamicSharedMemorySize,bytes));
    bool ok = true;
    for (Form form : {literal, omitted, chain, ordinary, striped})
    for (unsigned n : {128u,256u})
    for (bool ts : {false,true})
    for (bool trans : {false,true})
    for (bool acc : {false,true})
        if (form != ordinary || (!ts && !acc)) ok &= run(dev,n,ts,trans,acc,form);
    check(cudaFree(dev));
    return ok ? 0 : 1;
}
