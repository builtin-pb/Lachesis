// T1780: where stmatrix.m16n8.{x1,x2,x4}.trans.b8 stores each element, beside .m8n8{.trans}.b16 as calibration.
// One warp. The rows (one a supplier lane) lie at shuffled places 32 bytes apart in 1 KiB of shared memory filled with a
// byte no element has; lanes past the matrices' 8n offer an odd address. Each element's number is stored in two passes
// (its low 7 bits, then its high bits), so all 512 are told apart. The host gives every byte its place in Figure 111
// (S:35187-35195) or 110 and counts bytes that differ, and separately bytes changed outside the rows. Two other readings
// are scored beside it: element e in column 4 * (lane % 4) + e of row lane / 4 (four consecutive columns), and elements
// 2 and 3 exchanged with 0 and 1.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>

constexpr int TRIALS = 4096, SPAN = 1024;
enum Form { X1, X2, X4, H1, H2, H4, HT1, HT2, HT4, FORMS };
const char *names[] = {"m16n8.x1.trans.b8", "m16n8.x2.trans.b8", "m16n8.x4.trans.b8", "m8n8.x1.b16", "m8n8.x2.b16",
                       "m8n8.x4.b16", "m8n8.x1.trans.b16", "m8n8.x2.trans.b16", "m8n8.x4.trans.b16"};

__device__ __forceinline__ void put(int f, uint32_t p, const uint32_t *r) {
#define ST(n, s) case n: asm volatile("stmatrix.sync.aligned." s " [%0], {%1};" :: "r"(p), "r"(r[0]) : "memory"); break;
#define ST2(n, s) case n: asm volatile("stmatrix.sync.aligned." s " [%0], {%1, %2};" :: "r"(p), "r"(r[0]), "r"(r[1]) : "memory"); break;
#define ST4(n, s) case n: asm volatile("stmatrix.sync.aligned." s " [%0], {%1, %2, %3, %4};" :: "r"(p), "r"(r[0]), "r"(r[1]), "r"(r[2]), "r"(r[3]) : "memory"); break;
  switch (f) {
    ST(X1, "m16n8.x1.trans.shared.b8") ST2(X2, "m16n8.x2.trans.shared.b8") ST4(X4, "m16n8.x4.trans.shared.b8")
    ST(H1, "m8n8.x1.shared.b16") ST2(H2, "m8n8.x2.shared.b16") ST4(H4, "m8n8.x4.shared.b16")
    ST(HT1, "m8n8.x1.trans.shared.b16") ST2(HT2, "m8n8.x2.trans.shared.b16") ST4(HT4, "m8n8.x4.trans.shared.b16")
  }
}

// row q of trial t is at 32-byte slot (q * odd + shift) mod 32: a bijection
__host__ __device__ int slot(int t, int q) { return (q * (2 * (t % 16) + 1) + t / 16) % 32; }
__host__ __device__ int elems(int f) { return f <= X4 ? 4 : 2; }

template <int F> __global__ void run(uint8_t *out, int trials) {
  alignas(32) __shared__ uint8_t mem[SPAN];
  uint32_t l = threadIdx.x, base = (uint32_t)__cvta_generic_to_shared(mem);
  const int n = F % 3 == 0 ? 1 : F % 3 == 1 ? 2 : 4, k = elems(F);
  for (int t = 0; t < trials; t++)
    for (int pass = 0; pass < 2; pass++) {
      for (int i = l * 8; i < SPAN / 4; i += 256) for (int j = 0; j < 8; j++) ((volatile uint32_t *)mem)[i + j] = 0xeeeeeeee;
      __syncthreads();
      uint32_t r[4];
      for (int m = 0; m < 4; m++) {
        r[m] = 0;
        for (int e = 0; e < k; e++) {
          uint32_t id = (m * 32 + l) * k + e;
          uint32_t v = k == 4 ? (pass ? id >> 7 : id & 127) : (pass ? ~id & 0x7fff : id);
          r[m] |= v << (32 / k * e);
        }
      }
      put(F, l < 8 * n ? base + 32 * slot(t, l) : base + 1, r);
      __syncthreads();
      for (int j = 0; j < 32; j++) out[((size_t)t * 2 + pass) * SPAN + l * 32 + j] = ((volatile uint8_t *)mem)[l * 32 + j];
      __syncthreads();
    }
}

int main(int argc, char **argv) {
  int trials = argc > 1 ? atoi(argv[1]) : TRIALS, bad = 0;
  size_t size = (size_t)trials * 2 * SPAN;
  uint8_t *d; cudaMalloc(&d, size);
  std::vector<uint8_t> h(size);
  printf("%-20s %8s %12s %12s %10s | wrong under: consecutive columns, halves exchanged\n", "form", "trials", "elements", "wrong bytes", "outside");
  for (int f = 0; f < FORMS; f++) {
    cudaMemset(d, 0x55, size);
    switch (f) {
#define R(x) case x: run<x><<<1, 32>>>(d, trials); break;
      R(X1) R(X2) R(X4) R(H1) R(H2) R(H4) R(HT1) R(HT2) R(HT4)
    }
    cudaMemcpy(h.data(), d, size, cudaMemcpyDeviceToHost);
    if (cudaGetLastError() != cudaSuccess) { printf("%s: launch failed\n", names[f]); return 2; }
    int n = f % 3 == 0 ? 1 : f % 3 == 1 ? 2 : 4, k = elems(f), b = 4 / k;
    bool trans = f <= X4 || f >= HT1;
    long wrong[3] = {}, outside = 0;
    for (int t = 0; t < trials; t++) for (int pass = 0; pass < 2; pass++) {
      const uint8_t *got = &h[((size_t)t * 2 + pass) * SPAN];
      for (int rule = 0; rule < 3; rule++) {
        std::vector<uint8_t> want(SPAN, 0xee);
        for (int m = 0; m < n; m++) for (int l = 0; l < 32; l++) for (int e = 0; e < k; e++) {
          uint32_t id = (m * 32 + l) * k + e, v = k == 4 ? (pass ? id >> 7 : id & 127) : (pass ? ~id & 0x7fff : id);
          int row = l / 4 + 8 * (e / 2), col = 2 * (l % 4) + e % 2;     // Figures 110 and 111
          int q = 8 * m + (trans ? col : row), at = trans ? row : col;
          if (rule == 1 && k == 4) { q = 8 * m + l / 4; at = 4 * (l % 4) + e; }
          if (rule == 2 && k == 4) { q = 8 * m + col; at = l / 4 + 8 * (1 - e / 2); }
          for (int j = 0; j < b; j++) want[32 * slot(t, q) + b * at + j] = v >> (8 * j);
        }
        std::vector<char> in(SPAN, 0);
        for (int q = 0; q < 8 * n; q++) for (int j = 0; j < 16; j++) in[32 * slot(t, q) + j] = 1;
        for (int i = 0; i < SPAN; i++) {
          if (got[i] != want[i]) wrong[rule]++;
          if (!rule && !in[i] && got[i] != 0xee) outside++;
        }
      }
    }
    printf("%-20s %8d %12ld %12ld %10ld |", names[f], trials, (long)trials * n * 32 * k, wrong[0], outside);
    if (k == 4) printf(" %ld, %ld", wrong[1], wrong[2]);
    printf("\n"); bad += wrong[0] != 0;
  }
  return bad;
}
