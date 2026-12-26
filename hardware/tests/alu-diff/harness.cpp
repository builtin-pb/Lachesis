// ours's host side (README.md): every form's module in turn, one thread per input row.
//   harness MODDIR EXT INDIR OUTDIR MANIFEST
// MANIFEST lines: `id rows in_slots out_slots`. Each form's module is MODDIR/<id>.EXT: a cubin (`cubin`) or PTX
// (`ptx`, linked by the driver's JIT, its cubin written to OUTDIR/<id>.jit.cubin). INDIR/<id>.bin holds the rows'
// sources, 8 bytes per slot; OUTDIR/<id>.out receives the rows' destinations, 8 bytes per slot, prefilled with
// 0xa5 bytes (a slot's bytes past its store's width stay so). A module that fails to load is reported
// (`load_failed id`) and skipped; any other CUDA error stops the run.
#include "driver.hpp"

#include <cstdint>
#include <sstream>

namespace {

std::vector<std::uint8_t> readAll(const std::string& path) {
    std::ifstream in(path, std::ios::binary);
    if (!in) {
        std::cerr << "cannot read " << path << '\n';
        std::exit(2);
    }
    return {std::istreambuf_iterator<char>(in), {}};
}

}  // namespace

int main(int argc, char** argv) {
    if (argc != 6) {
        std::cerr << "usage: harness MODDIR cubin|ptx INDIR OUTDIR MANIFEST\n";
        return 2;
    }
    const std::string moddir = argv[1], ext = argv[2], indir = argv[3], outdir = argv[4];
    Device gpu;
    std::ifstream man(argv[5]);
    std::string line;
    int forms = 0, failed = 0;
    while (std::getline(man, line)) {
        std::istringstream ls(line);
        std::string id;
        std::uint32_t rows{}, ins{}, outs{};
        if (!(ls >> id >> rows >> ins >> outs)) continue;
        const std::string mod = moddir + "/" + id + "." + ext;
        CUmodule module{};
        if (ext == "cubin") {
            std::ifstream probe(mod, std::ios::binary);
            if (!probe) {
                std::cout << "load_failed " << id << " (no cubin)\n";
                ++failed;
                continue;
            }
            const CUresult rc = cuModuleLoad(&module, mod.c_str());
            if (rc != CUDA_SUCCESS) {
                std::cout << "load_failed " << id << " rc=" << rc << '\n';
                ++failed;
                continue;
            }
        } else {
            module = loadProbe(mod, outdir + "/" + id + ".jit.cubin");
        }
        CUfunction fn{};
        CUDA(cuModuleGetFunction(&fn, module, "probe"));
        const auto input = readAll(indir + "/" + id + ".bin");
        if (input.size() != std::size_t(rows) * ins * 8) {
            std::cerr << "input size mismatch for " << id << '\n';
            return 2;
        }
        CUdeviceptr in{}, out{};
        CUDA(cuMemAlloc(&in, input.size() + 8));
        CUDA(cuMemAlloc(&out, std::size_t(rows) * outs * 8 + 8));
        CUDA(cuMemcpyHtoDAsync(in, input.data(), input.size(), gpu.stream));
        CUDA(cuMemsetD8Async(out, 0xa5, std::size_t(rows) * outs * 8, gpu.stream));
        std::uint32_t n = rows;
        void* args[]{&in, &out, &n};
        CUDA(cuLaunchKernel(fn, (rows + 255) / 256, 1, 1, 256, 1, 1, 0, gpu.stream, args, nullptr));
        gpu.wait();
        std::vector<std::uint8_t> words(std::size_t(rows) * outs * 8);
        CUDA(cuMemcpyDtoHAsync(words.data(), out, words.size(), gpu.stream));
        gpu.wait();
        std::ofstream o(outdir + "/" + id + ".out", std::ios::binary);
        o.write(reinterpret_cast<const char*>(words.data()), words.size());
        CUDA(cuMemFree(in));
        CUDA(cuMemFree(out));
        CUDA(cuModuleUnload(module));
        ++forms;
    }
    std::cout << "forms_run=" << forms << " load_failed=" << failed << '\n';
    return 0;
}
