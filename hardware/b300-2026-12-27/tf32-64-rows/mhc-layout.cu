// T1620's one-CTA label test, M=64, TF32, Layout F (S:42879–42891,
// S:42949–42952, S:43022–43032). A and D always use the same lane base.
// The reference with A in shared memory distinguishes a common permutation
// of the rows on the way into A and out of D from the predicted mapping.
#include <cuda_runtime.h>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <initializer_list>

using U = uint32_t;
constexpr int cols = 256, cells = 128 * cols, bStart = 512;
struct Image { U sm[1024], tm[cells]; };
struct Shape { int n, d, a; };

// K-major, no swizzle, LBO 128 and SBO 256 bytes, as in T1620.
__device__ uint64_t desc(const U *p) {
    return ((__cvta_generic_to_shared(p) & 0x3ffffu) >> 4) |
           (8ull << 16) | (16ull << 32) | (1ull << 46);
}

template<bool tmemA>
__global__ void probe(const Image *in, U *out, U idesc, U d, U a) {
    __shared__ __align__(1024) U sm[1024];
    __shared__ __align__(8) uint64_t barrier;
    __shared__ U base;
    U tid = threadIdx.x, bar = __cvta_generic_to_shared(&barrier);
    for (int i = tid; i < 1024; i += 128) sm[i] = in->sm[i];
    if (tid == 0)
        asm volatile("mbarrier.init.shared::cta.b64 [%0], 1;" :: "r"(bar) : "memory");
    asm volatile("fence.proxy.async.shared::cta; fence.mbarrier_init.release.cluster;" ::: "memory");
    __syncthreads();
    if (tid < 32) {
        asm volatile("tcgen05.alloc.cta_group::1.sync.aligned.shared::cta.b32 [%0], %1;"
                     :: "r"(U(__cvta_generic_to_shared(&base))), "n"(cols) : "memory");
        asm volatile("tcgen05.relinquish_alloc_permit.cta_group::1.sync.aligned;" ::: "memory");
    }
    asm volatile("tcgen05.fence::before_thread_sync;" ::: "memory");
    __syncthreads();
    asm volatile("tcgen05.fence::after_thread_sync;" ::: "memory");
    U t = base, addr = t + ((tid / 32) << 21);
    for (int c = 0; c < cols; c += 4) {
        const U *v = in->tm + tid * cols + c;
        asm volatile("tcgen05.st.sync.aligned.32x32b.x4.b32 [%0], {%1,%2,%3,%4};"
                     :: "r"(addr+c), "r"(v[0]), "r"(v[1]), "r"(v[2]), "r"(v[3]) : "memory");
    }
    asm volatile("tcgen05.wait::st.sync.aligned; tcgen05.fence::before_thread_sync;" ::: "memory");
    __syncthreads();
    asm volatile("tcgen05.fence::after_thread_sync;" ::: "memory");
    if (tid == 0) {
#define TF32(A) "{ .reg .pred p; setp.ne.u32 p, %4, 0; " \
                "tcgen05.mma.cta_group::1.kind::tf32 [%0], " A ", %2, %3, {%4,%4,%4,%4}, p; }"
        if constexpr (tmemA)
            asm volatile(TF32("[%1]") :: "r"(t+d), "r"(t+a), "l"(desc(sm+bStart)), "r"(idesc), "r"(0u) : "memory");
        else
            asm volatile(TF32("%1") :: "r"(t+d), "l"(desc(sm)), "l"(desc(sm+bStart)), "r"(idesc), "r"(0u) : "memory");
#undef TF32
        asm volatile("tcgen05.commit.cta_group::1.mbarrier::arrive::one.shared::cluster.b64 [%0];"
                     :: "r"(bar) : "memory");
    }
    __syncwarp();
    auto start = clock64();
    for (;;) {
        U done;
        asm volatile("{ .reg .pred p; mbarrier.try_wait.parity.shared::cta.b64 p, [%1], 0;"
                     " selp.u32 %0, 1, 0, p; }" : "=r"(done) : "r"(bar) : "memory");
        if (done) break;
        // Do not read or deallocate on a missing completion.
        if (clock64() - start > 1000000000ll) asm volatile("trap;");
    }
    __syncwarp();
    asm volatile("tcgen05.fence::after_thread_sync;" ::: "memory");
    for (int c = 0; c < cols; c += 4) {
        U *v = out + tid * cols + c;
        U x, y, z, w;
        asm volatile("tcgen05.ld.sync.aligned.32x32b.x4.b32 {%0,%1,%2,%3}, [%4];"
                     " tcgen05.wait::ld.sync.aligned;"
                     : "=r"(x), "=r"(y), "=r"(z), "=r"(w) : "r"(addr+c) : "memory");
        v[0] = x; v[1] = y; v[2] = z; v[3] = w;
    }
    asm volatile("tcgen05.fence::before_thread_sync;" ::: "memory");
    __syncthreads();
    asm volatile("tcgen05.fence::after_thread_sync;" ::: "memory");
    if (tid < 32)
        asm volatile("tcgen05.dealloc.cta_group::1.sync.aligned.b32 %0, %1;"
                     :: "r"(t), "n"(cols) : "memory");
}

static U label(int row, int exponent) {
    float value = std::ldexp(float(128 + row), exponent);
    U word;
    std::memcpy(&word, &value, 4);
    return word;
}

static int offset(int r, int k) {
    return 64 * (r / 8) + 32 * (k / 4) + 4 * (r % 8) + k % 4;
}

#define CUDA(call) do { cudaError_t e = (call); if (e != cudaSuccess) { \
    std::printf("INCONCLUSIVE line %d %s: %s\n", __LINE__, #call, cudaGetErrorString(e)); return 2; \
} } while (0)

int main() {
    std::setvbuf(stdout, nullptr, _IONBF, 0);
    cudaDeviceProp p{};
    CUDA(cudaGetDeviceProperties(&p, 0));
    std::printf("device=%s cc=%d.%d runtime=%d\n", p.name, p.major, p.minor, CUDART_VERSION);
    if (p.major != 10 || p.minor != 3) { std::puts("INCONCLUSIVE need sm_103"); return 2; }
    Image in, *dev;
    U out[cells], *result;
    CUDA(cudaMalloc(&dev, sizeof in));
    CUDA(cudaMalloc(&result, sizeof out));
    bool pass = true;
    // The two Mega mHC D slots, then T1620's N=32 coordinates.
    for (Shape s : {Shape{24,128,0}, Shape{24,152,88}, Shape{32,0,192}}) {
        const U idesc = 0x04000910u | (U(s.n / 8) << 17);
        const int anchor = s.a < 128 ? 64 : 192;
        std::memset(in.sm, 0x3f, sizeof in.sm);
        for (int r = 0; r < 64; ++r) for (int k = 0; k < 8; ++k)
            in.sm[offset(r,k)] = label(r, k);
        // B selects k=j%8 and scales by 2^(8 floor(j/8)) to separate all j.
        for (int j = 0; j < s.n; ++j) for (int k = 0; k < 8; ++k)
            in.sm[bStart+offset(j,k)] = k == j%8 ? label(0, 8*(j/8)-7) : 0;
        for (int l = 0; l < 128; ++l) for (int c = 0; c < cols; ++c)
            in.tm[l*cols+c] = c/128 == s.a/128 ? label(l, c-anchor) : 0xdeadbeefu;
        CUDA(cudaMemcpy(dev, &in, sizeof in, cudaMemcpyHostToDevice));
        for (int lane : {0,16}) for (int mode : {-1,0,32}) {
            const bool shared = mode < 0;
            U d = (lane << 16) + s.d, a = (lane << 16) + s.a + (shared ? 0 : mode);
            std::printf("N=%d idesc=%08x lane=%d D=%d A=%s col=%u ", s.n, idesc,
                        lane, s.d, shared ? "shared" : "tmem", shared ? 0u : a & 65535u);
            CUDA(cudaMemset(result, 0xfe, sizeof out));
            if (shared) probe<false><<<1,128>>>(dev, result, idesc, d, a);
            else probe<true><<<1,128>>>(dev, result, idesc, d, a);
            CUDA(cudaGetLastError());
            CUDA(cudaMemcpy(out, result, sizeof out, cudaMemcpyDeviceToHost));
            int bad = 0, outside = 0, otherHalf = 0, compact = 0, original = 0;
            for (int l = 0; l < 128; ++l) for (int c = 0; c < cols; ++c) {
                int j = c - s.d, r = 16*(l/32) + l%16;
                U got = out[l*cols+c], want = in.tm[l*cols+c];
                const bool inside = l%32/16 == lane/16 && 0 <= j && j < s.n;
                if (inside) {
                    int exponent = shared ? j : s.a + mode - anchor + j;
                    want = label(shared ? r : l, exponent);
                    if (!shared) {
                        otherHalf += got == label(l ^ 16, exponent);
                        compact += got == label(lane+r, exponent);
                        original += got == label(l, s.a-anchor+j);
                    }
                }
                if (got != want) {
                    if (!bad && !outside)
                        std::printf("first=(lane %d col %d got %08x want %08x) ", l,c,got,want);
                    if (inside) ++bad; else ++outside;
                }
            }
            bool ok = !bad && !outside;
            std::printf("cells=%d bad=%d outside=%d", 64*s.n,bad,outside);
            if (!shared) {
                std::printf(" otherHalfMatches=%d compactMatches=%d originalMatches=%d", otherHalf,compact,original);
                ok &= otherHalf == 0 && compact == 16*s.n && original == (mode ? 0 : 64*s.n);
            }
            std::puts(ok ? " PASS" : " FAIL");
            pass &= ok;
        }
    }
    CUDA(cudaFree(result));
    CUDA(cudaFree(dev));
    std::puts(pass ? "VERDICT PASS" : "VERDICT FAIL");
    return pass ? 0 : 1;
}
