// T1781: fns.b32 against PTX's semantics block (S:10408-10432), run on the host.
// Runtime operands: every base 0..31, offsets -40..40, +-2^16 and +-(2^31 - 1), on fixed and random masks; the base given
// as .u32 and .s32. Immediates: PTX's four examples and the corners, which ptxas may fold. Offset -2^31, whose |offset| no .s32 holds, is
// scored alone. Then bases outside 0..31,
// undefined in PTX (S:10406): what the machine gives, against three guesses (none found; base mod 32; the block itself run
// from that base).
#include <cstdint>
#include <cstdio>
#include <vector>

struct Case { uint32_t mask; int32_t base, off; };

uint32_t block(uint32_t mask, int64_t base, int64_t off) {
  uint32_t d = 0xffffffff;
  if (off == 0) { if (base >= 0 && base < 32 && (mask >> base & 1)) d = (uint32_t)base; return d; }
  int64_t pos = base, count = (off < 0 ? -off : off) - 1, inc = off > 0 ? 1 : -1;
  while (pos >= 0 && pos < 32) {
    if (mask >> pos & 1) { if (count == 0) { d = (uint32_t)pos; break; } count--; }
    pos += inc;
  }
  return d;
}

__global__ void reg(const Case *c, uint32_t *d, int n) {
  for (int i = threadIdx.x + blockIdx.x * blockDim.x; i < n; i += blockDim.x * gridDim.x) {
    uint32_t u, s;
    asm volatile("{ .reg .u32 b; .reg .s32 o; mov.u32 b, %2; mov.s32 o, %3; fns.b32 %0, %1, b, o; }" : "=r"(u) : "r"(c[i].mask), "r"(c[i].base), "r"(c[i].off));
    asm volatile("{ .reg .s32 b; .reg .s32 o; mov.s32 b, %2; mov.s32 o, %3; fns.b32 %0, %1, b, o; }" : "=r"(s) : "r"(c[i].mask), "r"(c[i].base), "r"(c[i].off));
    d[2 * i] = u; d[2 * i + 1] = s;
  }
}

#define IMM(X) X(0xaaaaaaaa, 3, 1) X(0xaaaaaaaa, 3, -1) X(0xaaaaaaaa, 2, 1) X(0xaaaaaaaa, 2, -1) \
  X(0xaaaaaaaa, 5, 0) X(0xaaaaaaaa, 4, 0) X(0xaaaaaaaa, 0, 16) X(0xaaaaaaaa, 0, 17) X(0xaaaaaaaa, 31, -16) \
  X(0xaaaaaaaa, 31, -17) X(0xaaaaaaaa, 0, -1) X(1, 0, -1) X(1, 0, 1) X(1, 0, 0) X(0x80000000, 31, 0) \
  X(0x80000000, 31, 1) X(0x80000000, 31, -1) X(0x80000000, 0, 1) X(0, 0, 0) X(0, 31, 1) X(0xffffffff, 0, 32) \
  X(0xffffffff, 0, 33) X(0xffffffff, 31, -32) X(0xffffffff, 31, -33) X(0xffffffff, 7, -2147483647) X(0xffffffff, 7, 2147483647)
const Case imms[] = {
#define X(m, b, o) {(uint32_t)(m), b, (int32_t)(o##ll)},
  IMM(X)
#undef X
};
// each with all operands immediate, and with the mask in a register
__global__ void imm(const Case *c, uint32_t *d) {
  int i = 0;
#define X(m, b, o) { asm volatile("fns.b32 %0, " #m ", " #b ", " #o ";" : "=r"(d[2 * i])); \
                     asm volatile("fns.b32 %0, %1, " #b ", " #o ";" : "=r"(d[2 * i + 1]) : "r"(c[i].mask)); i++; }
  IMM(X)
#undef X
}

int main() {
  std::vector<uint32_t> masks = {0, 1, 0x80000000u, 0xaaaaaaaau, 0x55555555u, 0xffffffffu, 0x00f0c011u, 0x80000001u};
  uint32_t x = 2463534242u;
  for (int i = 0; i < 56; i++) { x ^= x << 13; x ^= x >> 17; x ^= x << 5; masks.push_back(i % 3 ? x : x & x << 7 & x >> 3); }
  std::vector<int32_t> offs; for (int o = -40; o <= 40; o++) offs.push_back(o);
  for (int32_t o : {INT32_MIN + 1, INT32_MAX, 1 << 16, -(1 << 16)}) offs.push_back(o);
  std::vector<Case> in, out, least;
  for (uint32_t m : masks) for (int b = 0; b < 32; b++) least.push_back({m, b, INT32_MIN});
  for (uint32_t m : masks) for (int32_t o : offs) for (int b = 0; b < 32; b++) in.push_back({m, b, o});
  for (uint32_t m : masks) for (int32_t o : offs) for (int32_t b : {32, 33, 47, 63, 64, 255, 256, 1 << 20, INT32_MAX, -1, -2, -32, INT32_MIN}) out.push_back({m, b, o});
  int bad = 0;
  auto go = [&](const std::vector<Case> &c, bool im) {
    Case *dc; uint32_t *dd; int n = (int)c.size(); std::vector<uint32_t> h(2 * n);
    cudaMalloc(&dc, n * sizeof(Case)); cudaMalloc(&dd, 2 * n * 4); cudaMemset(dd, 0x5a, 2 * n * 4);
    cudaMemcpy(dc, c.data(), n * sizeof(Case), cudaMemcpyHostToDevice);
    if (im) imm<<<1, 1>>>(dc, dd); else reg<<<64, 256>>>(dc, dd, n);
    cudaMemcpy(h.data(), dd, 2 * n * 4, cudaMemcpyDeviceToHost);
    if (cudaGetLastError() != cudaSuccess) { printf("launch failed\n"); exit(2); }
    cudaFree(dc); cudaFree(dd); return h;
  };
  auto score = [&](const char *name, const std::vector<Case> &c, bool im) {
    auto h = go(c, im); long wrong[2] = {}, none = 0; int shown = 0;
    for (size_t i = 0; i < c.size(); i++) {
      uint32_t w = block(c[i].mask, c[i].base, c[i].off); none += w == 0xffffffff;
      for (int j = 0; j < 2; j++) if (h[2 * i + j] != w) {
        wrong[j]++; if (shown++ < 12) printf("  %s mask %08x base %d offset %d: %08x, block %08x\n", name, c[i].mask, c[i].base, c[i].off, h[2 * i + j], w);
      }
    }
    printf("%-10s %8zu cases, %zu of them none found: wrong %ld and %ld\n", name, c.size(), (size_t)none, wrong[0], wrong[1]);
    bad += wrong[0] || wrong[1];
  };
  score("registers", in, false);
  score("immediates", std::vector<Case>(imms, imms + sizeof imms / sizeof *imms), true);
  auto h = go(least, false);
  long zero = 0, asBlock = 0; for (size_t i = 0; i < least.size(); i++) for (int j = 0; j < 2; j++) {
    zero += h[2 * i + j] == 0; asBlock += h[2 * i + j] == block(least[i].mask, least[i].base, INT32_MIN);
  }
  printf("offset -2^31: %zu results, %ld of them 0, %ld the block's (none found, 0xffffffff)\n", 2 * least.size(), zero, asBlock);
  h = go(out, false);
  printf("outside 0..31 (undefined): base, cases, results not none, not the base mod 32's, not the block's\n");
  for (int32_t b : {32, 33, 47, 63, 64, 255, 256, 1 << 20, INT32_MAX, -1, -2, -32, INT32_MIN}) {
    long n = 0, a = 0, m = 0, k = 0;
    for (size_t i = 0; i < out.size(); i++) if (out[i].base == b) for (int j = 0; j < 2; j++) {
      uint32_t g = h[2 * i + j]; n++; a += g != 0xffffffff; m += g != block(out[i].mask, b & 31, out[i].off); k += g != block(out[i].mask, b, out[i].off);
    }
    printf("  %11d %6ld %6ld %6ld %6ld\n", b, n, a, m, k);
  }
  return bad;
}
