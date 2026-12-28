// Probe the shared M-major A missing from the T1544 modes (hardware/tests/cta2-mma).
// One B300 cluster. Each of 16 products uses its own pair of nonzero k positions.
#include <cstdio>
#include <cuda_runtime.h>
#include <cuda_bf16.h>

#define CHECK(call) do { cudaError_t e = (call); if (e != cudaSuccess) { \
    std::fprintf(stderr, "%s failed: %s\n", #call, cudaGetErrorString(e)); return 2; } } while (0)

__device__ void meet() {
    asm volatile("barrier.cluster.arrive.release; barrier.cluster.wait.acquire;" ::: "memory");
}

__device__ unsigned swizzle(unsigned row, unsigned k) {
    return (128*k + 2*row) ^ ((k & 7)*16);
}

__global__ void __cluster_dims__(2,1,1) probe(unsigned *out) {
    extern __shared__ __align__(1024) unsigned char buf[];
    const unsigned t = threadIdx.x, rank = blockIdx.x;
    unsigned bar = __cvta_generic_to_shared(buf);
    unsigned handle = bar + 8;
    meet();
    if (t < 32) {
        asm volatile("tcgen05.alloc.cta_group::2.sync.aligned.shared::cta.b32 [%0], 512;"
                     "tcgen05.relinquish_alloc_permit.cta_group::2.sync.aligned;"
                     :: "r"(handle) : "memory");
    }
    if (t == 0) asm volatile("mbarrier.init.shared::cta.b64 [%0], 1;"
                            "fence.mbarrier_init.release.cluster;" :: "r"(bar) : "memory");
    for (unsigned e = t; e < 64*256; e += 128) {
        unsigned r = e%64, k = e/64, i = 64*rank+r, s = k/16;
        unsigned a = (3*s)%16, b = (a+7)%16;
        float x = k%16 == a ? i+1 : k%16 == b ? 1 : 0;
        float y = k%16 == a ? s+1 : k%16 == b ? 256*(i+1) : 0;
        *reinterpret_cast<__nv_bfloat16*>(buf+181248+swizzle(r,k)) = __float2bfloat16(x);
        *reinterpret_cast<__nv_bfloat16*>(buf+148480+swizzle(r,k)) = __float2bfloat16(y);
    }
    asm volatile("fence.proxy.async.shared::cta; tcgen05.fence::before_thread_sync;" ::: "memory");
    meet();
    asm volatile("tcgen05.fence::after_thread_sync;" ::: "memory");
    unsigned d = *reinterpret_cast<unsigned*>(buf+8) + 64;
    if (rank == 0 && t == 0) {
        for (unsigned s = 0; s < 16; ++s) {
            auto desc = 0x4000404000000000ull + ((bar>>4)&16320) + s*128;
            asm volatile("{ .reg .pred p; setp.ne.u32 p, %3, 0;"
                "tcgen05.mma.cta_group::2.kind::f16.collector::a::discard [%0], %1, %2, %4,"
                "{%5,%5,%5,%5,%5,%5,%5,%5}, p; }"
                :: "r"(d), "l"(desc+181248/16), "l"(desc+148480/16), "r"(s),
                   "r"(0x08218490u), "r"(0u) : "memory");
        }
        asm volatile("tcgen05.commit.cta_group::2.mbarrier::arrive::one.shared::cluster.multicast::cluster.b64 [%0], %1;"
                     :: "r"(bar), "h"((unsigned short)3) : "memory");
    }
    unsigned ready;
    do {
        asm volatile("{ .reg .pred p; mbarrier.try_wait.parity.acquire.cluster.shared::cta.b64 p, [%1], 0;"
                     "selp.b32 %0, 1, 0, p; }" : "=r"(ready) : "r"(bar) : "memory");
    } while (!ready);
    __syncwarp();
    asm volatile("tcgen05.fence::after_thread_sync;" ::: "memory");
    for (unsigned n = 0; n < 64; n += 8) {
        unsigned v[8];
        asm volatile("tcgen05.ld.sync.aligned.32x32b.x8.b32 {%0,%1,%2,%3,%4,%5,%6,%7}, [%8];"
                     "tcgen05.wait::ld.sync.aligned;"
                     : "=r"(v[0]),"=r"(v[1]),"=r"(v[2]),"=r"(v[3]),"=r"(v[4]),"=r"(v[5]),"=r"(v[6]),"=r"(v[7])
                     : "r"(d+((t&96)<<16)+n) : "memory");
        for (unsigned j=0; j<8; ++j) out[(rank*128+t)*64+n+j] = v[j];
    }
    asm volatile("tcgen05.fence::before_thread_sync;" ::: "memory");
    meet();
    if (t < 32) asm volatile("tcgen05.fence::after_thread_sync;"
        "tcgen05.dealloc.cta_group::2.sync.aligned.b32 %0, 512;" :: "r"(d-64) : "memory");
    meet();
}

int main() {
    constexpr unsigned bytes=231424;
    float got[2][128][64];
    unsigned *device;
    CHECK(cudaMalloc(&device,sizeof got));
    CHECK(cudaMemset(device,0xff,sizeof got));
    CHECK(cudaFuncSetAttribute(probe,cudaFuncAttributeMaxDynamicSharedMemorySize,bytes));
    probe<<<2,128,bytes>>>(device);
    CHECK(cudaGetLastError());
    CHECK(cudaDeviceSynchronize());
    CHECK(cudaMemcpy(got,device,sizeof got,cudaMemcpyDeviceToHost));
    CHECK(cudaFree(device));
    unsigned bad=0, swap=0, shift=0, shortChain=0;
    for (unsigned c=0; c<2; ++c) for (unsigned l=0; l<128; ++l) for (unsigned n=0; n<64; ++n) {
        unsigned i=c*64+l%64, j=n+64*(l/64);
        float y=got[c][l][n];
        unsigned want=136*(i+1)+4096*(j+1);
        if (y!=want && bad++<4) std::printf("rank %u lane %u col %u got %.9g expected %u\n",c,l,64+n,y,want);
        swap += y!=136*((i^64)+1)+4096*(j+1);
        shift += y!=136*((i+1)%128+1)+4096*(j+1);
        shortChain += y!=36*(i+1)+2048*(j+1);
    }
    std::printf("mismatches of 16384: predicted=%u rankSwap=%u rowShift=%u firstHalf=%u\n",bad,swap,shift,shortChain);
    return bad || swap!=16384 || shift!=16384 || shortChain!=16384;
}
