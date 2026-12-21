// Host for the NaN-extremum half-format probe.
//   GPU build:  harness inputs.bin kernel.cubin actual.bin  (two operands per case, or three for NANX0003 inputs)
//   CPU build (-DNAN_CPU_ONLY): harness inputs.bin [outputs.bin]  (parses and checks sizes only)
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <fstream>
#include <iostream>
#include <iterator>
#include <stdexcept>
#include <string>
#include <vector>

#ifndef NAN_CPU_ONLY
#include <cuda.h>
#endif

namespace {

struct Block {
    std::string name;
    std::vector<std::vector<std::uint32_t>> ops;  // one array per operand: two (NANX0001) or three (NANX0003)
};

std::vector<std::uint8_t> slurp(const char* path) {
    std::ifstream in(path, std::ios::binary);
    if (!in) throw std::runtime_error(std::string("cannot open ") + path);
    return {std::istreambuf_iterator<char>(in), std::istreambuf_iterator<char>()};
}

std::uint32_t word(const std::vector<std::uint8_t>& d, std::size_t at) {
    if (at + 4 > d.size()) throw std::runtime_error("truncated input file");
    return d[at] | d[at + 1] << 8 | d[at + 2] << 16 | static_cast<std::uint32_t>(d[at + 3]) << 24;
}

std::vector<Block> parse(const std::vector<std::uint8_t>& d) {
    if (d.size() < 12 || std::memcmp(d.data(), "NANX000", 7) != 0 || (d[7] != '1' && d[7] != '3'))
        throw std::runtime_error("bad magic");
    std::size_t arity = d[7] == '1' ? 2 : 3, pos = 12;
    std::vector<Block> blocks(word(d, 8));
    for (auto& blk : blocks) {
        if (pos + 36 > d.size()) throw std::runtime_error("truncated input file");
        blk.name.assign(reinterpret_cast<const char*>(&d[pos]), strnlen(reinterpret_cast<const char*>(&d[pos]), 32));
        std::uint32_t n = word(d, pos + 32);
        pos += 36;
        blk.ops.resize(arity);
        for (std::uint32_t i = 0; i < n; ++i)
            for (auto& op : blk.ops) {
                op.push_back(word(d, pos));
                pos += 4;
            }
    }
    if (pos != d.size()) throw std::runtime_error("trailing bytes in input file");
    return blocks;
}

[[maybe_unused]] std::uint64_t fnv(const std::uint8_t* p, std::size_t n) {
    std::uint64_t h = 1469598103934665603ull;
    for (std::size_t i = 0; i < n; ++i) h = (h ^ p[i]) * 1099511628211ull;
    return h;
}

#ifndef NAN_CPU_ONLY
#define CHECK(x) do { CUresult r_ = (x); if (r_ != CUDA_SUCCESS) { const char* m_ = "?"; cuGetErrorString(r_, &m_); \
    throw std::runtime_error(std::string(#x " failed: ") + m_); } } while (0)

std::vector<std::uint32_t> launch(CUmodule mod, const Block& blk) {
    CUfunction fn;
    CHECK(cuModuleGetFunction(&fn, mod, ("k_" + blk.name).c_str()));
    std::uint32_t n = static_cast<std::uint32_t>(blk.ops[0].size());
    std::vector<CUdeviceptr> dev(blk.ops.size() + 1);  // the operands, then the output
    std::vector<void*> args;
    for (std::size_t k = 0; k < dev.size(); ++k) {
        CHECK(cuMemAlloc(&dev[k], 4ull * n));
        if (k < blk.ops.size()) CHECK(cuMemcpyHtoD(dev[k], blk.ops[k].data(), 4ull * n));
        args.push_back(&dev[k]);
    }
    CHECK(cuMemsetD32(dev.back(), 0xdeadbeefu, n));
    args.push_back(&n);
    CHECK(cuLaunchKernel(fn, (n + 127) / 128, 1, 1, 128, 1, 1, 0, nullptr, args.data(), nullptr));
    CHECK(cuCtxSynchronize());
    std::vector<std::uint32_t> out(n);
    CHECK(cuMemcpyDtoH(out.data(), dev.back(), 4ull * n));
    for (auto p : dev) cuMemFree(p);
    return out;
}
#endif

}  // namespace

int main(int argc, char** argv) {
    try {
#ifdef NAN_CPU_ONLY
        if (argc != 2 && argc != 3) throw std::runtime_error("usage: harness inputs.bin [outputs.bin]");
        auto blocks = parse(slurp(argv[1]));
        std::size_t total = 0;
        for (auto& b : blocks) {
            std::printf("%-20s cases=%zu\n", b.name.c_str(), b.ops[0].size());
            total += b.ops[0].size();
        }
        std::printf("total cases=%zu\n", total);
        if (argc == 3) {
            auto out = slurp(argv[2]);
            if (out.size() != 4 * total) throw std::runtime_error("output size does not match the inputs");
            std::printf("outputs ok words=%zu fnv=%016llx\n", total, static_cast<unsigned long long>(fnv(out.data(), out.size())));
        }
#else
        if (argc != 4) throw std::runtime_error("usage: harness inputs.bin kernel.cubin actual.bin");
        auto blocks = parse(slurp(argv[1]));
        CHECK(cuInit(0));
        CUdevice dev;
        CHECK(cuDeviceGet(&dev, 0));
        char name[128];
        int major = 0, minor = 0;
        CHECK(cuDeviceGetName(name, sizeof name, dev));
        CHECK(cuDeviceGetAttribute(&major, CU_DEVICE_ATTRIBUTE_COMPUTE_CAPABILITY_MAJOR, dev));
        CHECK(cuDeviceGetAttribute(&minor, CU_DEVICE_ATTRIBUTE_COMPUTE_CAPABILITY_MINOR, dev));
        std::printf("nan-extremum-half on %s (cc %d.%d)\n", name, major, minor);
        if (major != 10 || minor != 3) std::printf("WARNING: not a cc 10.3 device; sm_103a cubin may not load\n");
        CUcontext ctx;
        CHECK(cuDevicePrimaryCtxRetain(&ctx, dev));
        CHECK(cuCtxSetCurrent(ctx));
        CUmodule mod;
        CHECK(cuModuleLoad(&mod, argv[2]));
        std::ofstream out(argv[3], std::ios::binary);
        for (auto& blk : blocks) {
            auto res = launch(mod, blk);
            out.write(reinterpret_cast<const char*>(res.data()), 4 * res.size());
            std::printf("launched %-20s cases=%zu\n", blk.name.c_str(), res.size());
        }
        out.close();
        if (!out) throw std::runtime_error("cannot write output");
        std::printf("DONE\n");
#endif
    } catch (const std::exception& e) {
        std::fprintf(stderr, "harness: %s\n", e.what());
        return 1;
    }
    return 0;
}
