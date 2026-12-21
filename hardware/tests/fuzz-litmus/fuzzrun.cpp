// fuzzrun: TRIBLIND1's blindrun (../triblind/blindrun.cpp) that also records every instance's outcome. It runs
// modules from export.py (entries `zero(launch)`, `test(launch, seed)`, `check(launch)`, globals `cnt[8]` u64,
// `outv[NI*max(NOUT,1)]` u32 and one 128-byte slot per instance in each location's global) and, after each `test`,
// copies back every instance's stored read registers and the first word of its slot of each named global.
//
// Usage: fuzzrun MANIFEST [--start K] [--only NAME]
// MANIFEST: one program per line, tab-separated: name cubin grid block cluster launches timeout_ms seed ni nout globals
// (globals: comma-separated names, `-` for none); `#` lines skipped. TRIFUZZ2: an optional 12th field gives one tensor
// map, `global:type:dims:strides:box` (type u32 or f16; dims, box comma-separated, innermost first; strides the byte
// strides of dimensions 1 and up, `-` for none), encoded over the module's global by cuTensorMapEncodeTiled (no
// interleave, no swizzle, element strides 1) and passed to `test` as a third parameter (export.py's map parameter).
// Output, one line per program, as blindrun's: name OK launches c0..c7 seconds outcomes | name LOADFAIL reason |
// name HANG launch=i (exit 3) | name FAULT error launch=i (exit 4); and DIR/<name>.hist, DIR the manifest's
// directory, one line per distinct outcome, most frequent first: its instance count, then the NOUT read values (the
// sidecar's counted reads, thread by thread, in program order) and the globals' final words (in the manifest's order).
// After HANG or FAULT the context is unusable: restart with --start (run.py does).
// Build: g++ -O2 -std=c++17 -I/usr/local/cuda-13.3/include fuzzrun.cpp -L/usr/local/cuda-13.3/lib64/stubs -lcuda
#include <cuda.h>
#include <unistd.h>

#include <algorithm>
#include <cctype>
#include <cerrno>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <sstream>
#include <string>
#include <thread>
#include <unordered_map>
#include <utility>
#include <vector>

using Clock = std::chrono::steady_clock;

struct Program {
    std::string name, cubin;
    unsigned grid{}, block{}, cluster{}, launches{}, timeoutMs{}, seed{}, ni{}, nout{};
    std::vector<std::string> globals;
    std::string tmap;  // the optional tensor map's spec, empty for none
};

constexpr unsigned kBatch = 32;                 // iterations enqueued between watchdog waits
constexpr unsigned kAuxGrid = 64, kAuxBlock = 256;  // launch shape of `zero` and `check`
constexpr unsigned kStride = 128;               // bytes per instance in each global (export.py's STRIDE)

static const char* errName(CUresult rc) {
    const char* name = nullptr;
    cuGetErrorName(rc, &name);
    return name ? name : "CUDA_ERROR_UNKNOWN";
}

static void setup(CUresult rc, const char* call) {
    if (rc == CUDA_SUCCESS) return;
    std::fprintf(stderr, "%s: %s\n", call, errName(rc));
    std::exit(2);
}

// A CUDA error once launches began: the context may be unusable, so leave at once.
static void fault(const Program& p, CUresult rc, unsigned launch) {
    std::printf("%s\tFAULT\t%s launch=%u\n", p.name.c_str(), errName(rc), launch);
    std::fflush(stdout);
    _exit(4);
}

static bool parseUnsigned(const std::string& s, unsigned& out) {
    if (s.empty() || !std::isdigit(static_cast<unsigned char>(s[0]))) return false;
    char* end = nullptr;
    errno = 0;
    const unsigned long v = std::strtoul(s.c_str(), &end, 10);
    if (*end != '\0' || errno != 0 || v > 0xffffffffUL) return false;
    out = static_cast<unsigned>(v);
    return true;
}

static std::vector<std::string> split(const std::string& line, char sep) {
    std::vector<std::string> f;
    std::stringstream fields(line);
    for (std::string field; std::getline(fields, field, sep);) f.push_back(field);
    return f;
}

// The whole manifest is read and checked before any CUDA call: a malformed line is the generator's bug.
static std::vector<Program> readManifest(const char* path) {
    std::ifstream in(path);
    if (!in) {
        std::fprintf(stderr, "cannot read %s\n", path);
        std::exit(2);
    }
    std::vector<Program> programs;
    std::string line;
    for (int number = 1; std::getline(in, line); ++number) {
        if (!line.empty() && line.back() == '\r') line.pop_back();
        if (line.empty() || line[0] == '#') continue;
        const std::vector<std::string> f = split(line, '\t');
        Program p;
        bool ok = (f.size() == 11 || f.size() == 12) && !f[0].empty() && !f[1].empty() && !f[10].empty();
        if (ok) {
            p.name = f[0];
            p.cubin = f[1];
            ok = parseUnsigned(f[2], p.grid) && parseUnsigned(f[3], p.block) && parseUnsigned(f[4], p.cluster) &&
                 parseUnsigned(f[5], p.launches) && parseUnsigned(f[6], p.timeoutMs) && parseUnsigned(f[7], p.seed) &&
                 parseUnsigned(f[8], p.ni) && parseUnsigned(f[9], p.nout) && p.grid > 0 && p.block > 0 &&
                 p.cluster > 0 && p.timeoutMs > 0 && p.ni > 0 && p.grid % p.cluster == 0;
            if (f[10] != "-") p.globals = split(f[10], ',');
            if (f.size() == 12 && f[11] != "-") p.tmap = f[11];
        }
        if (!ok) {
            std::fprintf(stderr, "%s:%d: malformed line (11 tab-separated fields; grid a multiple of cluster)\n", path,
                         number);
            std::exit(2);
        }
        programs.push_back(p);
    }
    return programs;
}

static void run(const Program& p, CUstream stream, const std::string& dir) {
    CUmodule module{};
    CUresult rc = cuModuleLoad(&module, p.cubin.c_str());
    if (rc != CUDA_SUCCESS) {
        std::printf("%s\tLOADFAIL\tcuModuleLoad:%s\n", p.name.c_str(), errName(rc));
        return;
    }
    std::string reason;  // the first failure; later lookups still run but are not reported
    auto need = [&](CUresult r, const char* what) {
        if (r != CUDA_SUCCESS && reason.empty()) reason = std::string(what) + ":" + errName(r);
    };
    CUfunction zero{}, test{}, check{};
    CUdeviceptr cnt{}, outv{};
    size_t bytes = 0, outBytes = 0;
    const unsigned stride = std::max(p.nout, 1u);  // export.py's NOUT
    const unsigned G = static_cast<unsigned>(p.globals.size());
    std::vector<CUdeviceptr> gptr(G);
    need(cuModuleGetFunction(&zero, module, "zero"), "zero");
    need(cuModuleGetFunction(&test, module, "test"), "test");
    need(cuModuleGetFunction(&check, module, "check"), "check");
    need(cuModuleGetGlobal(&cnt, &bytes, module, "cnt"), "cnt");
    need(cuModuleGetGlobal(&outv, &outBytes, module, "outv"), "outv");
    alignas(64) CUtensorMap tmap{};
    if (!p.tmap.empty() && reason.empty()) {
        const std::vector<std::string> t = split(p.tmap, ':');
        std::vector<cuuint64_t> dims, strides;
        std::vector<cuuint32_t> box, ones;
        bool ok = t.size() == 5 && (t[1] == "u32" || t[1] == "f16");
        if (ok) {
            for (const auto& x : split(t[2], ',')) dims.push_back(std::stoull(x));
            if (t[3] != "-") for (const auto& x : split(t[3], ',')) strides.push_back(std::stoull(x));
            for (const auto& x : split(t[4], ',')) box.push_back(static_cast<cuuint32_t>(std::stoul(x)));
            ok = !dims.empty() && strides.size() + 1 == dims.size() && box.size() == dims.size();
        }
        CUdeviceptr base{};
        size_t gb = 0;
        if (ok) need(cuModuleGetGlobal(&base, &gb, module, t[0].c_str()), "tmap global");
        if (ok && reason.empty()) {
            ones.assign(dims.size(), 1);
            need(cuTensorMapEncodeTiled(&tmap, t[1] == "u32" ? CU_TENSOR_MAP_DATA_TYPE_UINT32 : CU_TENSOR_MAP_DATA_TYPE_FLOAT16,
                                        static_cast<cuuint32_t>(dims.size()), reinterpret_cast<void*>(base), dims.data(),
                                        strides.data(), box.data(), ones.data(), CU_TENSOR_MAP_INTERLEAVE_NONE,
                                        CU_TENSOR_MAP_SWIZZLE_NONE, CU_TENSOR_MAP_L2_PROMOTION_NONE,
                                        CU_TENSOR_MAP_FLOAT_OOB_FILL_NONE), "tmap encode");
        }
        if (!ok && reason.empty()) reason = "tmap spec";
    }
    unsigned long long c[8]{};
    if (reason.empty() && bytes != sizeof c) reason = "cnt size";
    if (reason.empty() && outBytes != size_t{4} * p.ni * stride) reason = "outv size";
    for (unsigned g = 0; g < G && reason.empty(); ++g) {
        size_t gb = 0;
        need(cuModuleGetGlobal(&gptr[g], &gb, module, p.globals[g].c_str()), "global");
        if (reason.empty() && gb != size_t{kStride} * p.ni) reason = "global size " + p.globals[g];
    }
    if (reason.empty()) {
        const std::pair<CUfunction, unsigned> shapes[] = {{zero, kAuxBlock}, {check, kAuxBlock}, {test, p.block}};
        for (const auto& [function, block] : shapes) {
            int most = 0;
            need(cuFuncGetAttribute(&most, CU_FUNC_ATTRIBUTE_MAX_THREADS_PER_BLOCK, function), "attribute");
            if (reason.empty() && static_cast<unsigned>(most) < block) reason = "block";
        }
    }
    // one launch's record: NI*stride read words, then G blocks of NI final words
    const size_t perLaunch = size_t{p.ni} * (stride + G);
    uint32_t* host = nullptr;
    if (reason.empty()) need(cuMemAllocHost(reinterpret_cast<void**>(&host), perLaunch * 4 * kBatch), "host");
    if (!reason.empty()) {
        std::printf("%s\tLOADFAIL\t%s\n", p.name.c_str(), reason.c_str());
        if (host) cuMemFreeHost(host);
        cuModuleUnload(module);
        return;
    }

    CUlaunchAttribute cluster{};
    cluster.id = CU_LAUNCH_ATTRIBUTE_CLUSTER_DIMENSION;
    cluster.value.clusterDim.x = p.cluster;
    cluster.value.clusterDim.y = 1;
    cluster.value.clusterDim.z = 1;
    CUlaunchConfig config{};
    config.gridDimX = p.grid;
    config.gridDimY = config.gridDimZ = 1;
    config.blockDimX = p.block;
    config.blockDimY = config.blockDimZ = 1;
    config.sharedMemBytes = 0;
    config.hStream = stream;
    config.attrs = &cluster;
    config.numAttrs = 1;

    // the histogram: an outcome's nout + G words as raw bytes
    std::unordered_map<std::string, unsigned long long> hist;
    std::string key((p.nout + G) * 4, '\0');
    const auto begin = Clock::now();
    if ((rc = cuMemsetD8Async(cnt, 0, bytes, stream)) != CUDA_SUCCESS) fault(p, rc, 0);
    for (unsigned first = 0; first < p.launches; first += kBatch) {
        const unsigned last = std::min(p.launches, first + kBatch);
        for (unsigned i = first; i < last; ++i) {
            unsigned launch = i, seed = p.seed;  // parameters are copied at each launch call
            void* one[] = {&launch};
            void* two[] = {&launch, &seed, &tmap};  // `test` reads the third only where it declares it
            uint32_t* rec = host + perLaunch * (i - first);
            rc = cuLaunchKernel(zero, kAuxGrid, 1, 1, kAuxBlock, 1, 1, 0, stream, one, nullptr);
            if (rc != CUDA_SUCCESS) fault(p, rc, i);
            rc = p.cluster > 1 ? cuLaunchKernelEx(&config, test, two, nullptr)
                               : cuLaunchKernel(test, p.grid, 1, 1, p.block, 1, 1, 0, stream, two, nullptr);
            if (rc != CUDA_SUCCESS) fault(p, rc, i);
            rc = cuMemcpyDtoHAsync(rec, outv, outBytes, stream);
            if (rc != CUDA_SUCCESS) fault(p, rc, i);
            for (unsigned g = 0; g < G; ++g) {
                CUDA_MEMCPY2D m{};
                m.srcMemoryType = CU_MEMORYTYPE_DEVICE;
                m.srcDevice = gptr[g];
                m.srcPitch = kStride;
                m.dstMemoryType = CU_MEMORYTYPE_HOST;
                m.dstHost = rec + size_t{p.ni} * (stride + g);
                m.dstPitch = 4;
                m.WidthInBytes = 4;
                m.Height = p.ni;
                if ((rc = cuMemcpy2DAsync(&m, stream)) != CUDA_SUCCESS) fault(p, rc, i);
            }
            rc = cuLaunchKernel(check, kAuxGrid, 1, 1, kAuxBlock, 1, 1, 0, stream, one, nullptr);
            if (rc != CUDA_SUCCESS) fault(p, rc, i);
        }
        const auto enqueued = Clock::now();
        while ((rc = cuStreamQuery(stream)) == CUDA_ERROR_NOT_READY) {
            if (Clock::now() - enqueued >= std::chrono::milliseconds(p.timeoutMs)) {
                std::printf("%s\tHANG\tlaunch=%u\n", p.name.c_str(), first);
                std::fflush(stdout);
                _exit(3);
            }
            std::this_thread::sleep_for(std::chrono::microseconds(100));
        }
        if (rc != CUDA_SUCCESS) fault(p, rc, first);  // an asynchronous error from somewhere in this batch
        for (unsigned i = first; i < last; ++i) {
            const uint32_t* rec = host + perLaunch * (i - first);
            for (unsigned k = 0; k < p.ni; ++k) {
                if (p.nout) std::memcpy(&key[0], rec + size_t{k} * stride, size_t{4} * p.nout);
                for (unsigned g = 0; g < G; ++g)
                    std::memcpy(&key[4 * (p.nout + g)], rec + size_t{p.ni} * (stride + g) + k, 4);
                ++hist[key];
            }
        }
    }
    const double seconds = std::chrono::duration<double>(Clock::now() - begin).count();

    if ((rc = cuMemcpyDtoH(c, cnt, sizeof c)) != CUDA_SUCCESS) fault(p, rc, p.launches);
    std::vector<std::pair<unsigned long long, std::string>> rows;
    for (const auto& [k, n] : hist) rows.emplace_back(n, k);
    std::sort(rows.begin(), rows.end(), [](const auto& a, const auto& b) {
        return a.first != b.first ? a.first > b.first : a.second < b.second;
    });
    const std::string path = dir + "/" + p.name + ".hist";
    if (FILE* h = std::fopen(path.c_str(), "w")) {
        for (const auto& [n, k] : rows) {
            std::fprintf(h, "%llu", n);
            for (size_t w = 0; w < k.size() / 4; ++w) {
                uint32_t v;
                std::memcpy(&v, &k[4 * w], 4);
                std::fprintf(h, " %u", v);
            }
            std::fputc('\n', h);
        }
        std::fclose(h);
    } else {
        std::fprintf(stderr, "cannot write %s\n", path.c_str());
    }
    std::printf("%s\tOK\t%u", p.name.c_str(), p.launches);
    for (unsigned long long v : c) std::printf("\t%llu", v);
    std::printf("\t%.3f\t%zu\n", seconds, rows.size());
    cuMemFreeHost(host);
    if ((rc = cuModuleUnload(module)) != CUDA_SUCCESS) fault(p, rc, p.launches);
}

int main(int argc, char** argv) {
    std::setvbuf(stdout, nullptr, _IOLBF, 0);
    const char* manifest = nullptr;
    const char* only = nullptr;
    unsigned start = 0;
    for (int a = 1; a < argc; ++a) {
        if (!std::strcmp(argv[a], "--start") && a + 1 < argc && parseUnsigned(argv[a + 1], start)) {
            ++a;
        } else if (!std::strcmp(argv[a], "--only") && a + 1 < argc) {
            only = argv[++a];
        } else if (!manifest && argv[a][0] != '-') {
            manifest = argv[a];
        } else {
            manifest = nullptr;
            break;
        }
    }
    if (!manifest) {
        std::fprintf(stderr, "usage: %s MANIFEST [--start K] [--only NAME]\n", argv[0]);
        return 2;
    }
    const std::vector<Program> programs = readManifest(manifest);
    if (only && std::none_of(programs.begin(), programs.end(), [&](const Program& p) { return p.name == only; })) {
        std::fprintf(stderr, "no program named %s in %s\n", only, manifest);
        return 2;
    }
    std::string dir(manifest);
    dir = dir.find('/') == std::string::npos ? "." : dir.substr(0, dir.rfind('/'));

    setenv("CUDA_MODULE_LOADING", "EAGER", 1);
    setup(cuInit(0), "cuInit");
    CUdevice dev{};
    CUcontext context{};
    CUstream stream{};
    setup(cuDeviceGet(&dev, 0), "cuDeviceGet");
    setup(cuDevicePrimaryCtxRetain(&context, dev), "cuDevicePrimaryCtxRetain");
    setup(cuCtxSetCurrent(context), "cuCtxSetCurrent");
    setup(cuStreamCreate(&stream, CU_STREAM_NON_BLOCKING), "cuStreamCreate");
    char name[256]{};
    int major = 0, minor = 0, version = 0;
    setup(cuDeviceGetName(name, sizeof name, dev), "cuDeviceGetName");
    setup(cuDeviceGetAttribute(&major, CU_DEVICE_ATTRIBUTE_COMPUTE_CAPABILITY_MAJOR, dev), "cuDeviceGetAttribute");
    setup(cuDeviceGetAttribute(&minor, CU_DEVICE_ATTRIBUTE_COMPUTE_CAPABILITY_MINOR, dev), "cuDeviceGetAttribute");
    setup(cuDriverGetVersion(&version), "cuDriverGetVersion");
    std::printf("#device\t%s\tsm_%d%d\tdriver %d\n", name, major, minor, version);

    for (size_t k = start; k < programs.size(); ++k)
        if (!only || programs[k].name == only) run(programs[k], stream, dir);

    cuStreamDestroy(stream);
    cuDevicePrimaryCtxRelease(dev);
    return 0;
}
