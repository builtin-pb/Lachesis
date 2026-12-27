// Build with the headers of FlashMLA b18ed7442d.
#include <cuda.h>
#include <nvPTXCompiler.h>
#include <cutlass/cuda_host_adapter.hpp>
#include "cuda_kernels/legacy/sm100/prefill/sparse/fwd/head64/config.h"
#include <algorithm>
#include <array>
#include <bit>
#include <cmath>
#include <cstdio>
#include <cstring>
#include <fstream>
#include <random>
#include <stdexcept>
#include <string>
#include <vector>

using Kernel = legacy::sm100::prefill::sparse_fwd::head64::KernelTemplate<SparseAttnFwdMode::Prefill,576>;
using Params = SparseAttnFwdParams;
constexpr int H = Kernel::B_H, D = Kernel::D_Q, V = Kernel::D_V;
constexpr int Pool = 4096, K = 2048, MaxN = 3072;
constexpr int Smem = sizeof(Kernel::SharedMemoryPlan);
static_assert(Kernel::NUM_THREADS == 384 && Smem == 230704);
static_assert(sizeof(Params) == 152 && offsetof(Params, sm_scale_div_log2) == 32 &&
              offsetof(Params, topk_length) == 72 && offsetof(Params, lse) == 120);
const double scale = std::pow(1 + 0.1 * std::log(40.), 2) / std::sqrt(192.);

void require(bool ok, std::string const& message) {
    if (!ok) throw std::runtime_error(message);
}
void driver(CUresult r, const char* what) {
    if (r != CUDA_SUCCESS) {
        const char* text = nullptr;
        cuGetErrorString(r, &text);
        throw std::runtime_error(std::string(what) + " failed " + (text ? text : std::to_string(r)));
    }
}
#define CU(call) driver((call), #call)

// Compile the entire file, leaving the target, globals, entry and instructions intact.
struct Image {
    std::string entry;
    std::vector<char> cubin;
    explicit Image(const char* path) {
        std::ifstream file(path, std::ios::binary);
        std::string ptx((std::istreambuf_iterator<char>(file)), {});
        std::string tag = ".visible .entry ";
        size_t pos = ptx.find(tag);
        require(pos != ptx.npos && ptx.rfind(tag) == pos, "expected one PTX entry in " + std::string(path));
        pos += tag.size();
        entry = ptx.substr(pos, ptx.find('(', pos) - pos);
        require(entry.starts_with("_ZN6legacy5sm1007prefill10sparse_fwd6head6422sparse_attn_fwd_kernel") &&
                ptx.find(entry+"_param_0[152]") != ptx.npos &&
                ptx.find(entry+"_param_1[1280]") != ptx.npos, "wrong PTX entry or ABI");
        nvPTXCompilerHandle compiler;
        require(!nvPTXCompilerCreate(&compiler, ptx.size(), ptx.data()), "nvPTXCompilerCreate");
        const char* flags[] = {"--gpu-name=sm_103a"};
        size_t size = 0;
        if (nvPTXCompilerCompile(compiler, 1, flags)) {
            nvPTXCompilerGetErrorLogSize(compiler, &size);
            std::string log(size, '\0');
            nvPTXCompilerGetErrorLog(compiler, log.data());
            nvPTXCompilerDestroy(&compiler);
            throw std::runtime_error("PTX compilation failed " + log);
        }
        require(!nvPTXCompilerGetCompiledProgramSize(compiler, &size), "cubin size");
        cubin.resize(size);
        require(!nvPTXCompilerGetCompiledProgram(compiler, cubin.data()), "cubin");
        nvPTXCompilerDestroy(&compiler);
        printf("%s PTX=%zu sm_103a=%zu bytes\n", path, ptx.size(), size);
    }
    CUfunction load(CUmodule& module) const {
        CUfunction f;
        CU(cuModuleLoadData(&module, cubin.data()));
        CU(cuModuleGetFunction(&f, module, entry.c_str()));
        CU(cuFuncSetAttribute(f, CU_FUNC_ATTRIBUTE_MAX_DYNAMIC_SHARED_SIZE_BYTES, Smem));
        return f;
    }
};

// csrc/api/sparse_prefill.cpp:221–244. Strides in elements, no attention sink.
Params params(int n, int sms) {
    return {n, Pool, H, 1, D, V, K, float(scale), float(scale * 1.44269504f),
            nullptr, nullptr, nullptr, nullptr, nullptr, H*D, D, D, D, K, K,
            nullptr, nullptr, nullptr, H*V, V, SparseAttnFwdMode::Prefill, sms, nullptr};
}

// phase1.cuh:711–783. Use the production CuTe objects, including shape fields.
auto make_maps(Params const& p) {
    using namespace cute;
    auto make = [&](auto op, bf16* ptr, auto shape, int pitch, auto layout) {
        auto stride = make_stride(pitch, _1{}, p.h_q*pitch);
        return make_tma_copy(op, make_tensor(make_gmem_ptr(ptr), make_layout(shape, stride)), layout);
    };
    auto q = make_shape(p.h_q, V, p.s_q);
    auto r = make_shape(p.h_q, D-V, p.s_q);
    auto o = make_shape(p.h_q, p.d_v, p.s_q);
    auto main = make(SM90_TMA_LOAD{}, p.q, q, D, Kernel::SmemLayoutQNoPE{});
    auto rope = make(SM90_TMA_LOAD{}, p.q+V, r, D, Kernel::SmemLayoutQRoPE{});
    auto out = make(SM90_TMA_STORE{}, p.out, o, V, Kernel::SmemLayoutOTiles<1>{});
    CUtensorMap kv;
    uint64_t dims[] = {V, uint64_t(p.s_kv)}, stride[] = {p.stride_kv_s_kv*sizeof(bf16)};
    uint32_t box[] = {64,1}, step[] = {1,1};
    CU(cuTensorMapEncodeTiled(&kv, CU_TENSOR_MAP_DATA_TYPE_BFLOAT16, 2, p.kv, dims, stride,
        box, step, CU_TENSOR_MAP_INTERLEAVE_NONE, CU_TENSOR_MAP_SWIZZLE_128B,
        CU_TENSOR_MAP_L2_PROMOTION_L2_256B, CU_TENSOR_MAP_FLOAT_OOB_FILL_NONE));
    using Maps = Kernel::TmaParams<decltype(q), decltype(main), decltype(r), decltype(rope),
                                   decltype(o), decltype(out)>;
    static_assert(sizeof(Maps) == 1280 && alignof(Maps) == 128);
    static_assert(offsetof(Maps, tma_Q_nope) == 128 && offsetof(Maps, tma_Q_rope) == 512 &&
                  offsetof(Maps, tma_O) == 896 && offsetof(Maps, tensor_map_kv_nope) == 1152);
    return Maps{q, main, r, rope, o, out, kv};
}

constexpr int Counts[] = {0, 1, 63, 64, 65, K};
struct Case {
    int heads, n, count;  // -1 cycles through all six counts
    bool dense() const { return heads == H && count == K && (n == 1 || n == 148 || n == MaxN); }
};

struct Inputs {
    std::vector<bf16> q, kv;
    std::vector<int> ids, lengths;
    Inputs() : q(MaxN*H*D), kv(Pool*D), ids(MaxN*K), lengths(MaxN) {
        std::mt19937 gen(726);
        for (auto& x : kv) x = bf16((int(gen()%385)-192)/256.f);
    }
    void queries(int heads) {
        std::mt19937 gen(727);
        for (int t=0; t<MaxN; ++t) {
            auto row = q.data()+t*H*D;
            for (int i=0; i<heads*D; ++i) row[i] = bf16((int(gen()%385)-192)/256.f);
            std::fill(row+heads*D, row+H*D, bf16(0));
        }
        // A late high score forces the running centre to move on a long list.
        std::copy_n(kv.data()+(Pool-1)*D, D, q.data());
    }
    void lists(Case c) {
        std::mt19937 gen(10000*c.heads + c.n + c.count);
        for (int t=0; t<c.n; ++t) {
            int len = lengths[t] = c.count < 0 ? Counts[t%6] : c.count;
            int* row = ids.data()+t*K;
            for (int j=0; j<K; ++j) {
                int tile = j/64, warp = (j/4)%4;
                int id = gen()%(Pool-1);
                if (j >= len) {
                    // Both ordinary padding and physical slots outside the count.
                    if ((t+c.n)%3 || j%2) id = -1;
                } else if (!c.dense() && j > 1) {
                    if (j%13 == 3) id = -7;
                    if (j%17 == 5) id = Pool+3;
                    // phase1.cuh:465–475. Invalidate one producer's four int4s
                    // together, then a whole tile, beyond the three-stage prologue.
                    if (tile >= 3 && warp == tile%4) id = -1;
                    if (tile >= 3 && tile%5 == 4) id = Pool;
                }
                row[j] = id;
            }
            if (len > 1) row[1] = row[0];
            if (len == K) row[K-1] = Pool-1;
            if (c.count < 0 && t%12 == 11) std::fill_n(row,K,-1);
        }
    }
};

struct Reference {
    double maximum = -INFINITY, lse = INFINITY;
    std::array<double,V> out{};
};

// Independent, two-pass softmax over occurrences. The first 512 key features are V.
Reference reference(Inputs const& in, int t, int h) {
    Reference r;
    auto q = in.q.data()+(t*H+h)*D;
    std::vector<std::pair<const bf16*, double>> scores;
    for (int j=0; j<in.lengths[t]; ++j) {
        int i = in.ids[t*K+j];
        if (i < 0 || i >= Pool) continue;
        auto k = in.kv.data()+i*D;
        double s = 0;
        for (int d=0; d<D; ++d) s += double(float(q[d]))*float(k[d]);
        scores.emplace_back(k, s*scale);
        r.maximum = std::max(r.maximum, s*scale);
    }
    if (scores.empty()) return r;
    double sum = 0;
    for (auto [v,s] : scores) {
        double w = std::exp(s-r.maximum);
        sum += w;
        for (int d=0; d<V; ++d) r.out[d] += w*float(v[d]);
    }
    r.lse = r.maximum + std::log(sum);
    for (auto& x : r.out) x /= sum;
    return r;
}

struct Answer {
    std::vector<bf16> out;
    std::vector<float> maximum, lse;
    explicit Answer(int n) : out(n*H*V), maximum(n*H), lse(n*H) {}
};

struct Errors {
    int rows = 0;
    double out = 0, maximum = 0, lse = 0;

    bool check(Answer const& a, Reference const& r, int t, int h) {
        ++rows;
        auto error = [](double x, double y) {
            if (x == y) return 0.;
            return std::isfinite(x-y) ? std::abs(x-y) : double(INFINITY);
        };
        int i = t*H+h;
        double o = 0, m = error(a.maximum[i], r.maximum), l = error(a.lse[i], r.lse);
        for (int d=0; d<V; ++d) o = std::max(o, error(float(a.out[i*V+d]), r.out[d]));
        out = std::max(out,o);
        maximum = std::max(maximum,m);
        lse = std::max(lse,l);
        bool ok = o <= (std::isinf(r.lse) ? 0 : .01) && m <= .001 && l <= .001;
        if (!ok) printf("CPU mismatch token=%d head=%d |O|=%g |max|=%g |lse|=%g\n",t,h,o,m,l);
        return ok;
    }
};

template<class T> CUdeviceptr addr(T* p) { return reinterpret_cast<CUdeviceptr>(p); }
template<class T> T* allocate(size_t count) {
    CUdeviceptr ptr;
    CU(cuMemAlloc(&ptr, sizeof(T)*count));
    return reinterpret_cast<T*>(ptr);
}
template<class T> void send(T* p, T const* data, size_t count) {
    CU(cuMemcpyHtoD(addr(p), data, sizeof(T)*count));
}

// Use one set of addresses for all three calls. The default stream orders uploads,
// poison, launch and synchronous readback. No transfers inside timed intervals.
struct Launch {
    Params p;
    decltype(make_maps(p)) maps;
    Launch(Params base, int n) : p(base) {
        p.s_q = n;
        maps = make_maps(p);
    }
    void call(CUfunction f) {
        void* args[] = {&p, &maps};
        CU(cuLaunchKernel(f, p.s_q,1,1, Kernel::NUM_THREADS,1,1, Smem, p.stream, args, nullptr));
    }
    void run(CUfunction f, unsigned char poison, Answer& a) {
        size_t rows = p.s_q*H;
        CU(cuMemsetD8(addr(p.out), poison, rows*V*sizeof(bf16)));
        CU(cuMemsetD8(addr(p.max_logits), poison, rows*sizeof(float)));
        CU(cuMemsetD8(addr(p.lse), poison, rows*sizeof(float)));
        call(f);
        CU(cuMemcpyDtoH(a.out.data(), addr(p.out), rows*V*sizeof(bf16)));
        CU(cuMemcpyDtoH(a.maximum.data(), addr(p.max_logits), rows*sizeof(float)));
        CU(cuMemcpyDtoH(a.lse.data(), addr(p.lse), rows*sizeof(float)));
    }
    void time(CUfunction const (&f)[2]) {
        constexpr int pairs = 21;
        CUevent start, end;
        CU(cuEventCreate(&start, CU_EVENT_DEFAULT));
        CU(cuEventCreate(&end, CU_EVENT_DEFAULT));
        for (int i=0; i<8; ++i) call(f[i%2]);
        CU(cuStreamSynchronize(p.stream));
        float us[2][pairs];
        for (int i=0; i<pairs; ++i) for (int j=0; j<2; ++j) {
            int k = (i+j)%2;
            CU(cuEventRecord(start, p.stream));
            call(f[k]);
            CU(cuEventRecord(end, p.stream));
            CU(cuEventSynchronize(end));
            float ms;
            CU(cuEventElapsedTime(&ms, start, end));
            us[k][i] = ms*1000;
        }
        for (auto& times : us) std::sort(std::begin(times), std::end(times));
        printf("median_us n=%d heads=64 count=2048 pairs=%d shipped=%.3f edited=%.3f\n",
               p.s_q, pairs, us[0][pairs/2], us[1][pairs/2]);
        CU(cuEventDestroy(start));
        CU(cuEventDestroy(end));
    }
};

template<class T>
bool match(char const* label, std::vector<T> const& a, std::vector<T> const& b,
           int n, int width, bool control) {
    size_t row = width*sizeof(T);
    auto x = reinterpret_cast<unsigned char const*>(a.data());
    auto y = reinterpret_cast<unsigned char const*>(b.data());
    if (control && !std::memcmp(x, y, row)) {
        printf("control unchanged %s head=0\n", label);
        return false;
    }
    size_t lo = control ? H*row : 0, hi = n*H*row;
    if (!std::memcmp(x+lo,y+lo,hi-lo)) return true;
    while (x[lo] == y[lo]) ++lo;
    printf("%s %s token=%zu head=%zu feature=%zu byte=%zu first=%02x second=%02x\n",
           control ? "control changed another token" : "PTX mismatch", label,
           lo/row/H, lo/row%H, lo%row/sizeof(T), lo, x[lo], y[lo]);
    return false;
}

bool compare(Answer const& a, Answer const& b, int n, bool control) {
    bool o = match("O", a.out, b.out, n, V, control);
    bool m = match("max", a.maximum, b.maximum, n, 1, control);
    bool l = match("lse", a.lse, b.lse, n, 1, control);
    return o && m && l;
}

void self_test(Inputs& in) {
    auto p = params(1,148);
    require(std::bit_cast<unsigned>(p.sm_scale) == 0x3e0a7ab9 &&
            std::bit_cast<unsigned>(p.sm_scale_div_log2) == 0x3e47c895, "sample scale");
    // Known answer at Q=0. Negative and too-large indices contribute nothing,
    // slot 0 counts twice, and the sixth position lies outside the count.
    int ids[] = {0,-1,Pool,1,0,2};
    std::copy_n(ids,6,in.ids.data());
    in.lengths[0] = 5;
    std::fill_n(in.q.data(), D, bf16(0));
    auto r = reference(in,0,0);
    require(r.maximum == 0 && std::abs(r.lse-std::log(3.)) < 1e-14, "CPU normalization");
    for (int i=0; i<V; ++i)
        require(r.out[i] == (2.*float(in.kv[i])+float(in.kv[D+i]))/3., "CPU weighted value");
    in.lengths[0] = 0;
    r = reference(in,0,0);
    require(r.maximum == -INFINITY && r.lse == INFINITY && r.out == std::array<double,V>{},
            "CPU sentinel");
}

int run(bool cpu, Image const& shipped, Image const& edited) {
    require(shipped.entry == edited.entry && shipped.cubin != edited.cubin, "expected two builds of one entry");
    Inputs in;
    self_test(in);
    Params p = params(MaxN, 0);
    CUdevice device{};
    CUcontext ctx{};
    CUmodule modules[2]{};
    CUfunction f[2]{};
    if (!cpu) {
        CU(cuInit(0));
        int count, major, minor, version;
        CU(cuDeviceGetCount(&count));
        require(count == 1, "select one B300 with CUDA_VISIBLE_DEVICES");
        CU(cuDeviceGet(&device, 0));
        char name[256];
        CU(cuDeviceGetName(name, sizeof(name), device));
        CU(cuDeviceGetAttribute(&major, CU_DEVICE_ATTRIBUTE_COMPUTE_CAPABILITY_MAJOR, device));
        CU(cuDeviceGetAttribute(&minor, CU_DEVICE_ATTRIBUTE_COMPUTE_CAPABILITY_MINOR, device));
        CU(cuDeviceGetAttribute(&p.num_sm, CU_DEVICE_ATTRIBUTE_MULTIPROCESSOR_COUNT, device));
        CU(cuDriverGetVersion(&version));
        printf("%s sm_%d%d SMs=%d driver=%d\n", name, major, minor, p.num_sm, version);
        require(major == 10 && minor == 3 && std::strstr(name, "B300"), "expected B300");
        CU(cuDevicePrimaryCtxRetain(&ctx, device));
        CU(cuCtxSetCurrent(ctx));
        f[0] = shipped.load(modules[0]);
        f[1] = edited.load(modules[1]);
        p.q = allocate<bf16>(in.q.size());
        p.kv = allocate<bf16>(in.kv.size());
        p.indices = allocate<int>(in.ids.size());
        p.topk_length = allocate<int>(MaxN);
        p.out = allocate<bf16>(MaxN*H*V);
        p.max_logits = allocate<float>(MaxN*H);
        p.lse = allocate<float>(MaxN*H);
        send(p.kv, in.kv.data(), in.kv.size());
    }
    Answer a(cpu ? 1 : MaxN), b(cpu ? 1 : MaxN);
    Errors errors;
    int cases = 0, equal = 0, controls = 0, passed = 0;
    size_t bytes = 0;
    for (int heads : {32,64}) {
        in.queries(heads);
        if (!cpu) send(p.q, in.q.data(), in.q.size());
        for (int n : {1,2,148,301,MaxN}) for (int len : {0,1,63,64,65,K,-1}) {
            if (len < 0 && n < 6) continue;
            Case c{heads,n,len};
            in.lists(c);
            ++cases;
            printf("case=%d heads=%d n=%d count=%d ", cases, heads, n, len);
            auto ref = reference(in,0,0);
            int control_len = in.lengths[0] ? 0 : 1;
            int control_id = 0;
            if (cpu) {
                require(std::isfinite(ref.maximum) == (control_len == 0), "first token");
                in.lengths[0] = control_len;
                in.ids[0] = control_id;
                auto changed = reference(in,0,0);
                require(ref.maximum != changed.maximum && ref.lse != changed.lse && ref.out != changed.out,
                        "ineffective control");
                auto store = [](Answer& dst, Reference const& x) {
                    for (int i=0; i<V; ++i) dst.out[i] = bf16(float(x.out[i]));
                    dst.maximum[0] = x.maximum;
                    dst.lse[0] = x.lse;
                };
                store(a,ref);
                store(b,ref);
                require(compare(a,b,1,false) && errors.check(a,ref,0,0), "CPU baseline");
                store(b,changed);
                require(compare(a,b,1,true), "CPU control");
                puts("CPU only");
                continue;
            }
            send(p.indices, in.ids.data(), n*K);
            send(p.topk_length, in.lengths.data(), n);
            Launch launch(p,n);
            launch.run(f[0], 0xa5, a);
            launch.run(f[1], 0x5a, b);
            bool same = compare(a,b,n,false);
            equal += same;
            bytes += size_t(n)*H*(V*sizeof(bf16)+2*sizeof(float));
            bool ok = errors.check(b,ref,0,0);
            auto sample = [&](int t, int h) {
                ok &= errors.check(b,reference(in,t,h),t,h);
            };
            sample(n-1,heads-1);
            sample(n/2,heads/2);
            if (len < 0) { sample(5,31); sample(11,0); }
            // Flip only token zero from empty to one slot, or from nonempty to empty.
            send(p.topk_length, &control_len, 1);
            send(p.indices, &control_id, 1);
            launch.run(f[1], 0x5a, a);
            bool changed = compare(b,a,n,true);
            controls += changed;
            passed += same && ok && changed;
            printf("PTX=%s control=%s CPU=%s\n", same?"PASS":"FAIL",changed?"PASS":"FAIL",ok?"PASS":"FAIL");
            if (c.dense()) {
                send(p.topk_length, in.lengths.data(),1);
                send(p.indices, in.ids.data(),1);
                launch.time(f);
            }
        }
    }
    if (cpu) {
        printf("CPU PASS %d cases, both PTX assembled, no device calls\n",cases);
        return 0;
    }
    printf("CPU rows=%d worst_abs O=%.9g max=%.9g lse=%.9g\n", errors.rows, errors.out, errors.maximum, errors.lse);
    printf("cases=%d equal=%d bytes=%zu controls=%d passed=%d\n",cases,equal,bytes,controls,passed);
    for (auto ptr : {addr(p.q),addr(p.kv),addr(p.indices),addr(p.topk_length),
                     addr(p.out),addr(p.max_logits),addr(p.lse)}) CU(cuMemFree(ptr));
    for (auto module : modules) CU(cuModuleUnload(module));
    CU(cuDevicePrimaryCtxRelease(device));
    return passed == cases ? 0 : 1;
}

int main(int argc, char** argv) try {
    setvbuf(stdout, nullptr, _IOLBF, 0);
    require(argc == 4 && (std::string(argv[1]) == "--check" || std::string(argv[1]) == "--gpu"),
            "usage: compare --check|--gpu shipped.ptx kernel.ptx");
    Image shipped(argv[2]), edited(argv[3]);
    return run(std::string(argv[1]) == "--check", shipped, edited);
} catch (std::exception const& e) {
    fprintf(stderr, "ERROR %s\n", e.what());
    return 2;
}
