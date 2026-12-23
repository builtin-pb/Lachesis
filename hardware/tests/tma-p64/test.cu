// What a tile load through a 16U4_ALIGN16B map (.b4x16_p64) leaves in shared memory: the data's places, the padding, the
// mbarrier credit, an out-of-bounds row.
#include <cuda.h>
#include <cuda_runtime.h>
#include <cstdio>
#include <cstdint>
#include <cstring>
struct Map { alignas(64) uint64_t w[16]; };
__global__ void ld2(const __grid_constant__ Map map, uint8_t* out, uint32_t* info, int x, int y, int expect, uint32_t canary) {
    __shared__ alignas(128) uint8_t t[1024];
    __shared__ alignas(8) uint64_t bar;
    uint32_t tid = threadIdx.x;
    for (int i = tid; i < 256; i += 32) ((uint32_t*)t)[i] = canary + (i & 0xF) * 0x01010101u;
    uint32_t mb = (uint32_t)__cvta_generic_to_shared(&bar), dst = (uint32_t)__cvta_generic_to_shared(t);
    if (tid == 0) { asm volatile("mbarrier.init.shared::cta.b64 [%0], 1;" :: "r"(mb) : "memory"); }
    asm volatile("fence.proxy.async.shared::cta;" ::: "memory"); asm volatile("fence.mbarrier_init.release.cluster;" ::: "memory");
    __syncthreads();
    if (tid == 0) {
        uint32_t e = expect; asm volatile("mbarrier.arrive.expect_tx.shared::cta.b64 _, [%0], %1;" :: "r"(mb), "r"(e) : "memory");
        asm volatile("cp.async.bulk.tensor.2d.shared::cluster.global.tile.mbarrier::complete_tx::bytes [%0], [%1, {%2, %3}], [%4];"
                     :: "r"(dst), "l"(&map), "r"(x), "r"(y), "r"(mb) : "memory");
    }
    uint32_t done = 0;
    for (long k = 0; k < 2000000 && !done; k++)
        asm volatile("{\n.reg .pred P;\nmbarrier.test_wait.parity.shared::cta.b64 P, [%1], 0;\nselp.u32 %0, 1, 0, P;\n}" : "=r"(done) : "r"(mb) : "memory");
    __syncthreads();
    for (int k = 0; k < 20000; k++) asm volatile("nanosleep.u32 100;");
    for (int i = tid; i < 1024; i += 32) out[i] = t[i];
    if (tid == 0) info[0] = done;
}
#define CK(x) do { int e_ = (int)(x); if (e_) { printf("ERR %d line %d\n", e_, __LINE__); return 1; } } while (0)
int main() {
    uint8_t* g; CK(cudaMalloc(&g, 4096)); uint8_t h[4096]; for (int i = 0; i < 4096; i++) h[i] = (uint8_t)((i * 37 + 11) | 1); CK(cudaMemcpy(g, h, 4096, cudaMemcpyHostToDevice));
    uint8_t* o; uint32_t* inf; CK(cudaMallocManaged(&o, 1024)); CK(cudaMallocManaged(&inf, 4));
    // tensor 256 elements (128 bytes) by 8 rows, stride 160 bytes; box 128 elements (64 bytes, 128 with padding) by 4
    struct { CUtensorMapSwizzle s; const char* n; } sw[2] = {{CU_TENSOR_MAP_SWIZZLE_NONE, "none"}, {CU_TENSOR_MAP_SWIZZLE_128B, "128"}};
    for (auto& s : sw) {
        CUtensorMap m; cuuint64_t dims[2] = {256, 8}, str[1] = {160}; cuuint32_t box[2] = {128, 4}, st[2] = {1, 1};
        CK(cuTensorMapEncodeTiled(&m, CU_TENSOR_MAP_DATA_TYPE_16U4_ALIGN16B, 2, (void*)g, dims, str, box, st, CU_TENSOR_MAP_INTERLEAVE_NONE, s.s, CU_TENSOR_MAP_L2_PROMOTION_NONE, CU_TENSOR_MAP_FLOAT_OOB_FILL_NONE));
        Map mm; memcpy(&mm, &m, 128);
        for (auto c : {0xA0A0A0A0u, 0x50505050u}) for (auto p : {std::pair<int,int>{0, 0}, {128, 2}, {128, 6}, {0, -1}}) for (int ex : {512, 256}) {
            ld2<<<1, 32>>>(mm, o, inf, p.first, p.second, ex, c); CK(cudaDeviceSynchronize());
            int bad = 0, kept = 0, zero = 0, other = 0, out = 0;
            for (int r = 0; r < 4; r++) for (int b = 0; b < 128; b++) {
                int l = r * 128 + b; int a = s.s == CU_TENSOR_MAP_SWIZZLE_NONE ? l : l ^ ((l / 128 % 8) * 16); // 16-byte atoms, base 0 mod 1024
                int y = p.second + r; uint8_t can = (uint8_t)((c & 0xFF) + ((a / 4) & 0xF));
                if (b % 16 < 8) { uint8_t want = y < 0 || y >= 8 ? 0 : h[y * 160 + p.first / 2 + (b / 16) * 8 + b % 16]; bad += o[a] != want; }
                else { if (o[a] == can) kept++; else if (o[a] == 0) zero++; else other++; }
            }
            for (int a = 512; a < 1024; a++) out += o[a] != (uint8_t)((c & 0xFF) + ((a / 4) & 0xF));
            printf("PAD swizzle=%s canary=%08x at (%d,%d) expect_tx=%d completed=%u data_off=%d of 256, padding: kept %d zero %d other %d; bytes past the box changed %d\n", s.n, c, p.first, p.second, ex, inf[0], bad, kept, zero, other, out);
        }
    }
}
