// ours: run a proved toy kernel's cubin (or a litmus program's) many times and check every launch's output words
// against what its theorem (or the litmus file's `final` lines) says. Driver API for the cubin under test; the runtime
// API only for the harness's own kernels: `poison` (before every launch, one CTA per SM holding all of its shared
// memory, filling it with POISON, so a load that misses the store it should read returns POISON or an older launch's
// value), and `flood` (optional, `--traffic 1`: global load/store traffic from every SM on another stream for the whole
// run). Exit 0: all launches ran (failures are counted, not fatal); 3: a launch did not finish within the timeout
// (printed `HANG`); 4: a launch or the harness faulted (printed `FAULT`).
//
// Kinds (`--kind`), each with the theorem's check:
//   bar      toy_bar(p): *p == 1 when the block has more than 32 threads (BarHandoff.output), else p untouched.
//   mb       mbar_handoff(): nothing observable; the launch must finish without fault (Proofs/Small/MbHandoff/Ends.lean, no_fault).
//   mbobs    mbar_handoff(obs), the observed copy: obs[t] == 1 for every reader t != 0 (MbHandoff.output); obs[0] untouched.
//   ring     ring(out, n): out[t] == (0 + ... + n-1) mod 2^32 for t >= 1 (RingKernel.output); out[0] untouched.
//   counter  last_arriver(inp, partial, ctr, out): out == the left fold of add.rn.f32 from +0 over inp[0..G-1]
//            (LastArriver.output, input_read); also partial[j] == inp[j] and ctr == G (reported apart).
//   copy     bulk_handoff(src, dst): dst[t] == src[t % 4] (CopyHandoff output).
//   probe    the harness's own: a fresh CTA's static shared words must read POISON (calibrates `poison`).
//   lit      a litmus module: `--set name=v,v,...` resets a module global before each launch (others zeroed),
//            `--zero name` zeroes one (every global named by `--set`, `--zero` or `--final` is zeroed first),
//            `--final name+off=v` checks a word after it (a `--final` global not `--set` starts as POISON words).
// Inputs vary per launch (`--seed`): counter's inp are random floats of mixed sign and exponent, copy's src random words.
#include <cuda.h>
#include <cuda_runtime.h>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <string>
#include <vector>
#include <map>
#include <chrono>
#include <unistd.h>

#define POISON 0xDEADBEEFu

#define DRV(x) do { CUresult r_ = (x); if (r_ != CUDA_SUCCESS) { const char *s_ = 0; cuGetErrorString(r_, &s_); \
  printf("FAULT %s: %s\n", #x, s_ ? s_ : "?"); fflush(stdout); _exit(4);} } while (0)
#define RT(x) do { cudaError_t r_ = (x); if (r_ != cudaSuccess) { printf("FAULT %s: %s\n", #x, cudaGetErrorString(r_)); \
  fflush(stdout); _exit(4);} } while (0)

__global__ void poison(unsigned words) {
  extern __shared__ unsigned sm[];
  for (unsigned i = threadIdx.x; i < words; i += blockDim.x) ((volatile unsigned *)sm)[i] = POISON;
  __syncthreads();
}

// The poison's calibration (`--kind probe`): a CTA's static shared word read before anything writes it, as a stale load
// would; it must read POISON after `poison` ran.
__global__ void probe(unsigned *out) {
  __shared__ unsigned w[4];
  out[threadIdx.x] = ((volatile unsigned *)w)[threadIdx.x & 3];
}

__global__ void flood(unsigned *buf, size_t n, volatile int *stop) {
  size_t i = blockIdx.x * (size_t)blockDim.x + threadIdx.x, step = (size_t)gridDim.x * blockDim.x;
  unsigned acc = 0;
  for (unsigned it = 0;; ++it) {
    for (size_t j = i; j < n; j += step * 8) {
      acc += ((volatile unsigned *)buf)[j];
      ((volatile unsigned *)buf)[(j + step * 4) % n] = acc;
    }
    if (*stop) break;
  }
  if (acc == 0x12345678u) buf[0] = acc;
}

static uint64_t rng_state;
static uint32_t rnd() { rng_state ^= rng_state << 13; rng_state ^= rng_state >> 7; rng_state ^= rng_state << 17; return (uint32_t)rng_state; }
static float rnd_float() {  // mixed sign and exponent, finite
  uint32_t m = rnd() & 0x7fffff, e = 100 + rnd() % 50, s = rnd() & 1;
  uint32_t b = (s << 31) | (e << 23) | m; float f; memcpy(&f, &b, 4); return f;
}

int main(int argc, char **argv) {
  std::string cubin, kind, entry;
  unsigned grid = 1, block = 1, n = 0, traffic = 0, poison_on = 1;
  uint64_t launches = 1000, batch = 512, seed = 1;
  double timeout_s = 10;
  std::vector<std::pair<std::string, std::vector<uint32_t>>> sets;
  std::vector<std::pair<std::string, uint32_t>> finals;  // "name+off" -> value
  std::vector<std::string> zeros;  // litmus globals zeroed before each launch (every global is, before its `--set`)
  for (int i = 1; i + 1 < argc; i += 2) {
    std::string k = argv[i], v = argv[i + 1];
    if (k == "--cubin") cubin = v; else if (k == "--kind") kind = v; else if (k == "--entry") entry = v;
    else if (k == "--grid") grid = atoi(v.c_str()); else if (k == "--block") block = atoi(v.c_str());
    else if (k == "--n") n = strtoul(v.c_str(), 0, 0); else if (k == "--traffic") traffic = atoi(v.c_str());
    else if (k == "--poison") poison_on = atoi(v.c_str());
    else if (k == "--launches") launches = strtoull(v.c_str(), 0, 0); else if (k == "--batch") batch = strtoull(v.c_str(), 0, 0);
    else if (k == "--seed") seed = strtoull(v.c_str(), 0, 0); else if (k == "--timeout") timeout_s = atof(v.c_str());
    else if (k == "--set") { auto eq = v.find('='); std::vector<uint32_t> xs; std::string r = v.substr(eq + 1);
      for (size_t p = 0; p < r.size();) { size_t c = r.find(',', p); if (c == std::string::npos) c = r.size();
        xs.push_back(strtoul(r.substr(p, c - p).c_str(), 0, 0)); p = c + 1; } sets.push_back({v.substr(0, eq), xs}); }
    else if (k == "--zero") zeros.push_back(v);
    else if (k == "--final") { auto eq = v.find('='); finals.push_back({v.substr(0, eq), (uint32_t)strtoul(v.substr(eq + 1).c_str(), 0, 0)}); }
    else { printf("FAULT unknown option %s\n", k.c_str()); return 4; }
  }
  rng_state = seed * 0x9E3779B97F4A7C15ull + 1;
  if (kind == "lit") batch = 1;
  if (batch > launches) batch = launches;

  DRV(cuInit(0));
  CUdevice dev; DRV(cuDeviceGet(&dev, 0));
  CUcontext ctx; DRV(cuDevicePrimaryCtxRetain(&ctx, dev)); DRV(cuCtxSetCurrent(ctx));
  RT(cudaSetDevice(0));
  cudaDeviceProp prop; RT(cudaGetDeviceProperties(&prop, 0));
  int smem_optin = 0; RT(cudaDeviceGetAttribute(&smem_optin, cudaDevAttrMaxSharedMemoryPerBlockOptin, 0));
  CUmodule mod = 0; if (kind != "probe") DRV(cuModuleLoad(&mod, cubin.c_str()));
  if (entry.empty()) {
    entry = kind == "bar" ? "toy_bar" : (kind == "mb" || kind == "mbobs") ? "mbar_handoff" : kind == "ring" ? "ring"
          : kind == "counter" ? "last_arriver" : kind == "copy" ? "bulk_handoff" : "";
  }
  CUfunction fn = 0;
  if (mod) { DRV(cuModuleGetFunction(&fn, mod, entry.c_str())); DRV(cuFuncSetAttribute(fn, CU_FUNC_ATTRIBUTE_PREFERRED_SHARED_MEMORY_CARVEOUT, 100)); }
  else RT(cudaFuncSetAttribute(probe, cudaFuncAttributePreferredSharedMemoryCarveout, 100));
  RT(cudaFuncSetAttribute(poison, cudaFuncAttributeMaxDynamicSharedMemorySize, smem_optin));
  RT(cudaFuncSetAttribute(poison, cudaFuncAttributePreferredSharedMemoryCarveout, 100));
  printf("device %s sms %d smem_optin %d kind %s entry %s grid %u block %u n %u launches %llu traffic %u poison %u seed %llu\n",
         prop.name, prop.multiProcessorCount, smem_optin, kind.c_str(), entry.c_str(), grid, block, n,
         (unsigned long long)launches, traffic, poison_on, (unsigned long long)seed);

  cudaStream_t s, sf; RT(cudaStreamCreateWithFlags(&s, cudaStreamNonBlocking)); RT(cudaStreamCreateWithFlags(&sf, cudaStreamNonBlocking));
  // Per-launch layout: each launch of a batch has its own words at `stride` apart.
  size_t words = 0;
  if (kind == "bar") words = 1; else if (kind == "probe" || kind == "mbobs" || kind == "ring" || kind == "copy") words = block;
  else if (kind == "counter") words = 2 * (size_t)grid + 2;  // inp[G], partial[G], ctr, out
  size_t stride = ((words + 63) / 64) * 64 + 64;  // 256-byte multiple plus a gap line
  if (kind == "copy") stride += 64;               // src's 16 bytes after dst, 16-aligned
  uint32_t *host = 0, *init = 0;
  RT(cudaHostAlloc(&host, stride * batch * 4 + 4, 0)); RT(cudaHostAlloc(&init, stride * batch * 4 + 4, 0));
  uint32_t *dbuf = 0; if (stride * batch) RT(cudaMalloc(&dbuf, stride * batch * 4));

  // Litmus globals.
  std::map<std::string, std::pair<CUdeviceptr, size_t>> glob;
  auto global = [&](const std::string &nm) { auto it = glob.find(nm); if (it != glob.end()) return it->second;
    CUdeviceptr p; size_t sz; DRV(cuModuleGetGlobal(&p, &sz, mod, nm.c_str())); return glob[nm] = {p, sz}; };
  std::vector<std::string> zero_globals;
  for (auto &f : finals) { std::string nm = f.first.substr(0, f.first.find('+')); global(nm); }
  for (auto &st : sets) global(st.first);
  for (auto &z : zeros) global(z);

  int *stop_h = 0, *stop_d = 0;
  unsigned *fbuf = 0; size_t fn_words = (size_t)1 << 28;  // 1 GiB of traffic buffer
  if (traffic) {
    RT(cudaHostAlloc(&stop_h, sizeof(int), cudaHostAllocMapped)); *stop_h = 0;
    RT(cudaHostGetDevicePointer(&stop_d, stop_h, 0));
    RT(cudaMalloc(&fbuf, fn_words * 4)); RT(cudaMemset(fbuf, 0, fn_words * 4));
    // The flood asks for the shared-memory carveout `poison` needs, else its resident CTAs fix a smaller one and
    // `poison` never becomes resident beside them.
    RT(cudaFuncSetAttribute(flood, cudaFuncAttributePreferredSharedMemoryCarveout, 100));
    flood<<<prop.multiProcessorCount, 256, 0, sf>>>(fbuf, fn_words, stop_d);
    RT(cudaGetLastError());
  }

  // Every CTA holds 1 KiB of reserved shared memory, so beside a resident flood CTA `poison` asks 1 KiB less (the
  // `probe` rows with `--traffic 1` check that it still covers a fresh CTA's words).
  int psmem = smem_optin - (traffic ? 1024 : 0);
  uint64_t done = 0, checked = 0, failures = 0, extra_checked = 0, extra_fail = 0, shown = 0;
  std::map<std::string, uint64_t> outcomes;
  auto t0 = std::chrono::steady_clock::now();
  while (done < launches) {
    uint64_t k = std::min<uint64_t>(batch, launches - done);
    // Prepare inputs and poison outputs.
    for (uint64_t b = 0; b < k; ++b) {
      uint32_t *w = &init[b * stride];
      for (size_t j = 0; j < stride; ++j) w[j] = POISON;
      if (kind == "counter") {
        for (unsigned j = 0; j < grid; ++j) { float f = rnd_float(); memcpy(&w[j], &f, 4); }
        for (unsigned j = 0; j < grid; ++j) w[grid + j] = 0x7fc0dead;  // a NaN: a stale partial shows in out
        w[2 * grid] = 0;  // the counter starts at zero (the host zeroes it)
      }
      if (kind == "copy") for (int j = 0; j < 4; ++j) w[stride - 64 + j] = rnd();
    }
    if (dbuf) RT(cudaMemcpyAsync(dbuf, init, stride * k * 4, cudaMemcpyHostToDevice, s));
    for (uint64_t b = 0; b < k; ++b) {
      if (kind == "lit") {
        for (auto &g : glob) RT(cudaMemsetAsync((void *)g.second.first, 0, g.second.second, s));
        for (auto &st : sets) { auto g = global(st.first);
          RT(cudaMemcpyAsync((void *)g.first, st.second.data(), st.second.size() * 4, cudaMemcpyHostToDevice, s)); }
        for (auto &f : finals) { std::string nm = f.first.substr(0, f.first.find('+')); auto g = global(nm);
          std::vector<uint32_t> p(g.second / 4, POISON); bool isset = false; for (auto &st : sets) if (st.first == nm) isset = true;
          if (!isset) RT(cudaMemcpyAsync((void *)g.first, p.data(), g.second, cudaMemcpyHostToDevice, s)); RT(cudaStreamSynchronize(s)); }
      }
      if (poison_on) { poison<<<prop.multiProcessorCount, 1024, psmem, s>>>(psmem / 4); RT(cudaGetLastError()); }
      CUdeviceptr base = (CUdeviceptr)(dbuf + b * stride);
      CUdeviceptr a0 = base, a1 = base + 4 * (CUdeviceptr)grid, a2 = base + 8 * (CUdeviceptr)grid, a3 = a2 + 4,
                  src = base + 4 * (stride - 64);
      void *args[4]; unsigned nn = n;
      if (kind == "bar" || kind == "mbobs") args[0] = &a0;
      else if (kind == "ring") { args[0] = &a0; args[1] = &nn; }
      else if (kind == "counter") { args[0] = &a0; args[1] = &a1; args[2] = &a2; args[3] = &a3; }
      else if (kind == "copy") { args[0] = &src; args[1] = &a0; }
      if (kind == "probe") { probe<<<grid, block, 0, s>>>((unsigned *)a0); RT(cudaGetLastError()); } else
      DRV(cuLaunchKernel(fn, grid, 1, 1, block, 1, 1, 0, (CUstream)s, (kind == "mb" || kind == "lit") ? nullptr : args, nullptr));
    }
    if (dbuf) RT(cudaMemcpyAsync(host, dbuf, stride * k * 4, cudaMemcpyDeviceToHost, s));
    auto deadline = std::chrono::steady_clock::now() + std::chrono::duration<double>(timeout_s);
    cudaError_t q;
    while ((q = cudaStreamQuery(s)) == cudaErrorNotReady) {
      if (std::chrono::steady_clock::now() > deadline) {
        printf("HANG after %llu launches (batch of %llu not done in %.1f s)\n", (unsigned long long)done, (unsigned long long)k, timeout_s);
        fflush(stdout); _exit(3);
      }
      usleep(50);
    }
    if (q != cudaSuccess) { printf("FAULT after %llu launches: %s\n", (unsigned long long)done, cudaGetErrorString(q)); fflush(stdout); _exit(4); }
    // Check.
    for (uint64_t b = 0; b < k; ++b) {
      uint32_t *w = &host[b * stride], *in = &init[b * stride];
      auto bad = [&](const char *what, size_t j, uint32_t got, uint32_t want) {
        ++failures; char key[96]; snprintf(key, sizeof key, "%s=%08x", what, got); ++outcomes[key];
        if (shown++ < 10) printf("FAIL launch %llu %s[%zu] = %08x, want %08x\n", (unsigned long long)(done + b), what, j, got, want); };
      if (kind == "probe") { for (unsigned t = 0; t < block; ++t) { ++checked; if (w[t] != POISON) bad("probe", t, w[t], POISON); } }
      else if (kind == "bar") { uint32_t want = block > 32 ? 1 : POISON; ++checked; if (w[0] != want) bad("p", 0, w[0], want); }
      else if (kind == "mbobs") { for (unsigned t = 0; t < block; ++t) { uint32_t want = t ? 1 : POISON; ++checked; if (w[t] != want) bad("obs", t, w[t], want); } }
      else if (kind == "ring") { uint32_t sum = (uint32_t)((uint64_t)n * (n ? n - 1 : 0) / 2);
        for (unsigned t = 0; t < block; ++t) { uint32_t want = t ? sum : POISON; ++checked; if (w[t] != want) bad("out", t, w[t], want); } }
      else if (kind == "copy") { for (unsigned t = 0; t < block; ++t) { uint32_t want = in[stride - 64 + t % 4]; ++checked; if (w[t] != want) bad("dst", t, w[t], want); } }
      else if (kind == "counter") {
        volatile float acc = 0.0f; for (unsigned j = 0; j < grid; ++j) { float x; memcpy(&x, &in[j], 4); acc = acc + x; }
        float a = acc; uint32_t want; memcpy(&want, &a, 4); ++checked; if (w[2 * grid + 1] != want) bad("out", 0, w[2 * grid + 1], want);
        for (unsigned j = 0; j < grid; ++j) { ++extra_checked; if (w[grid + j] != in[j]) { ++extra_fail; } }
        ++extra_checked; if (w[2 * grid] != grid) ++extra_fail;
      }
      else if (kind == "lit") {
        std::string key;
        for (auto &f : finals) { std::string nm = f.first.substr(0, f.first.find('+')); size_t off = f.first.find('+') == std::string::npos ? 0 : atoi(f.first.substr(f.first.find('+') + 1).c_str());
          auto g = global(nm); uint32_t v; DRV(cuMemcpyDtoH(&v, g.first + off, 4)); ++checked;
          char kv[64]; snprintf(kv, sizeof kv, "%s=%u ", f.first.c_str(), v); key += kv; if (v != f.second) { ++failures; } }
        ++outcomes[key];
      }
    }
    done += k;
  }
  double secs = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
  if (traffic) { *stop_h = 1; __sync_synchronize(); RT(cudaStreamSynchronize(sf)); }
  RT(cudaDeviceSynchronize());
  printf("RESULT launches %llu checked %llu failures %llu", (unsigned long long)done, (unsigned long long)checked, (unsigned long long)failures);
  if (kind == "counter") printf(" partial_ctr_checked %llu partial_ctr_failures %llu", (unsigned long long)extra_checked, (unsigned long long)extra_fail);
  printf(" seconds %.2f\n", secs);
  for (auto &o : outcomes) printf("OUTCOME %s count %llu\n", o.first.c_str(), (unsigned long long)o.second);
  return 0;
}
