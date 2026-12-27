// B300, one CTA. A layout measurement for the two dense .ws forms.
// Compile and run as described in model.md. No FlashMLA or CUTLASS required.
#include <cuda_runtime.h>
#include <cstdio>
#include <cstdlib>

static void check(cudaError_t e) {
    if (e != cudaSuccess) {
        std::fprintf(stderr, "%s\n", cudaGetErrorString(e));
        std::exit(2);
    }
}

__device__ unsigned sw(unsigned x) { return x ^ (16 * ((x / 128) % 8)); }
__device__ unsigned short bf(unsigned n) { return __float_as_uint(float(n)) >> 16; }

__device__ void waitDone(unsigned addr) {
    asm volatile("{ .reg .pred done; again: "
                 "mbarrier.try_wait.parity.shared::cta.b64 done, [%0], 0;"
                 "@!done bra again; }"
                 "tcgen05.fence::after_thread_sync;" :: "r"(addr) : "memory");
}

__global__ void measure(float *out) {
    extern __shared__ __align__(1024) unsigned char s[];
    const unsigned r = threadIdx.x;
    const unsigned start = __cvta_generic_to_shared(s);
    const unsigned copy = start + 67584, full = copy + 8, alloc = copy + 16;
    if (r == 0) {
        asm volatile("mbarrier.init.shared::cta.b64 [%0], 1;"
                     "mbarrier.init.shared::cta.b64 [%1], 1;"
                     "fence.mbarrier_init.release.cluster;" :: "r"(copy), "r"(full) : "memory");
    }
    if (r < 32) {
        asm volatile("tcgen05.alloc.cta_group::1.sync.aligned.shared::cta.b32 [%0], %1;"
                     "tcgen05.relinquish_alloc_permit.cta_group::1.sync.aligned;"
                     :: "r"(alloc), "r"(512u) : "memory");
    }
    auto *a = reinterpret_cast<unsigned short *>(s);
    for (unsigned k = 0; k != 16; ++k) {
        // In QK, make the two copies of A observably different.
        a[sw(128*r+2*k)/2] = bf(k == 0 ? r+1 : 0);
        a[16384/2+sw(128*r+2*k)/2] = bf(k == 0 ? r+1 : 0);
        if (r < 64) a[(32768+16*r+1024*(k/8)+2*(k%8))/2] = bf(k == 0 ? r+1 : 0);
        for (unsigned n = r; n < 256; n += 128)
            a[34816/2+sw(8192*(n/64)+128*k+2*(n%64))/2] = bf(k == 0 ? n+1 : 0);
    }
    asm volatile("fence.proxy.async.shared::cta;" ::: "memory");
    __syncthreads();
    if (*reinterpret_cast<unsigned *>(s+67600) != 0) asm volatile("trap;");
    if (r == 0) {
        auto q = 0x4000404000010000ull | (start >> 4);
        auto k = 0x4000404000010000ull | ((start+16384) >> 4);
        auto p = 0x0000400800400000ull | ((start+32768) >> 4);
        auto v = 0x4000404002000000ull | ((start+34816) >> 4);
        asm volatile("tcgen05.fence::after_thread_sync;"
                     "tcgen05.cp.cta_group::1.128x256b [%2], %0;"
                     "tcgen05.commit.cta_group::1.mbarrier::arrive::one.shared::cluster.b64 [%1];"
                     :: "l"(q), "r"(copy), "r"(256u) : "memory");
        waitDone(copy);
        asm volatile("{ .reg .pred en; setp.ne.u32 en, 0, 0;"
                     "tcgen05.mma.ws.cta_group::1.kind::f16 [%4], [%5], %0, %6, en, 0;"
                     "tcgen05.mma.ws.cta_group::1.kind::f16 [%7], %1, %2, %8, en, 0;"
                     "tcgen05.commit.cta_group::1.mbarrier::arrive::one.shared::cluster.b64 [%3]; }"
                     :: "l"(k), "l"(p), "l"(v), "r"(full), "r"(400u), "r"(256u),
                        "r"(0x04200490u), "r"(0u), "r"(0x04410490u) : "memory");
    }
    waitDone(full);
    for (unsigned j = 0; j < 192; ++j) {
        unsigned addr = ((r & ~31u) << 16) + (j < 64 ? 400+j : j-64);
        unsigned x;
        asm volatile("tcgen05.ld.sync.aligned.32x32b.x1.b32 {%0}, [%1];"
                     "tcgen05.wait::ld.sync.aligned;" : "=r"(x) : "r"(addr) : "memory");
        out[192*r+j] = __uint_as_float(x);
    }
    asm volatile("tcgen05.fence::before_thread_sync;" ::: "memory");
    __syncthreads();
    if (r < 32)
        asm volatile("tcgen05.dealloc.cta_group::1.sync.aligned.b32 %0, %1;" :: "r"(0u), "r"(512u) : "memory");
}

int main() {
    cudaDeviceProp p{};
    check(cudaGetDeviceProperties(&p, 0));
    std::printf("device %s sm_%d%d\n", p.name, p.major, p.minor);
    if (p.major != 10 || p.minor != 3) return 2;
    float *dev, host[128*192];
    check(cudaMalloc(&dev, sizeof host));
    check(cudaFuncSetAttribute(measure, cudaFuncAttributeMaxDynamicSharedMemorySize, 68608));
    measure<<<1,128,68608>>>(dev);
    check(cudaGetLastError());
    check(cudaMemcpy(host, dev, sizeof host, cudaMemcpyDeviceToHost));
    check(cudaFree(dev));
    unsigned bad[2]{};
    for (unsigned r = 0; r < 128; ++r)
        for (unsigned j = 0; j < 192; ++j) {
            bool pv = j >= 64;
            unsigned col = pv ? j-64+128*(r/64) : j+64*(r/64);
            float want = (1+(pv ? r%64 : r))*(1+col);
            float got = host[192*r+j];
            if (got != want && bad[pv]++ < 8)
                std::printf("%s lane %u offset %u expected %g got %g\n",
                            pv ? "PV" : "QK", r, pv ? j-64 : j, want, got);
        }
    std::printf("QK %u/8192, PV %u/16384 mismatches\n", bad[0], bad[1]);
    return bad[0] || bad[1];
}
