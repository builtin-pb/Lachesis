// fa4-error run: launches kernels/in-scope/fa4-1cta.ptx's cubin as Contract.launch describes and dumps its inputs and
// outputs for check.cpp. Read the record's README (hardware/b300-2026-12-14/T1552/README.md) first.
// usage: run <cubin> <outdir> <family> <sq> <sk> <nh> <nb> <g>[,<g>...] <seed>
//   Q, K, V: Contract.tensor's layout (head dimension fastest, then rows, heads, batches), .f16, from common.hpp's family
//   generator, or, for family file:<dir>, read from <dir>/{q,k,v}.u16 (capture.py's activations); O the same layout; LSE (batch, head, row), row stride 1, head stride sq, batch stride sq * nh (param 4).
//   Tensor maps: this driver's cuTensorMapEncodeTiled, dims (128, rows, nh, nb), byte strides (256, 256 rows,
//   256 rows nh), box (64, 128, 1, 1), element strides 1, 128-byte swizzle (Values.swizzle), no interleave, OOB fill
//   none (zeros), .f16. Parameters as Contract.launch: 0 sq, 1 sk, 4 LSE's pointer and strides, 5-8 the maps, 9 the
//   scale (common.hpp hostScale), 12 and 14 Contract.divider of the query blocks and the heads, 16 the tiles
//   qb * nh * nb, every other byte 0. 512 threads, 232448 bytes of dynamic shared memory, grid (g, 1, 1).
//   Before each launch O and LSE (and 64 KiB guards on each side) are filled with sentinels; after it the guards must
//   be intact and Q, K, V equal to the host's copies. The first g's O and LSE are dumped; every later g's must equal them bit for bit.
// Writes outdir/{q,k,v,o}.u16, lse.u32 and meta.txt. Exit 1 on a CUDA error, 3 on a guard or g-to-g difference.
#include "../common/driver.hpp"
#include "common.hpp"

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <iomanip>

using namespace fa4e;

namespace {
constexpr const char* kEntry =
    "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_object_at__tensor0000o11101213_"
    "tensor0000o11101213_tensor0000o10111213_tensor0000o11101213_tensorptrf32_gmem__0";
constexpr unsigned kThreads = 512, kDyn = 232448;
// parameter sizes, from the entry's declaration (Contract.paramLayout)
constexpr std::array<unsigned, 18> kParamSize{16, 16, 16, 16, 40, 128, 128, 128, 128, 4, 32, 32, 12, 4, 12, 4, 4, 4};

std::vector<unsigned> parseList(const std::string& s) {
    std::vector<unsigned> v;
    std::stringstream ss(s);
    std::string item;
    while (std::getline(ss, item, ',')) v.push_back(unsigned(std::stoul(item)));
    return v;
}

// Contract.Divider, checked over every index below 2^31 the kernel's quotient can see.
void checkDivider(const Divider& d) {
    std::atomic<std::uint64_t> bad{0};
    parallelFor(std::uint64_t(1) << 31, 16, [&](std::size_t lo, std::size_t hi) {
        std::uint64_t b = 0;
        for (std::uint64_t x = lo; x < hi; ++x) b += quot(d, x) != x / d.n;
        bad += b;
    });
    if (bad) throw std::runtime_error("divider of " + std::to_string(d.n) + " fails at " + std::to_string(bad.load()) + " indices");
}
}  // namespace

int main(int argc, char** argv) {
    if (argc != 10) {
        std::cerr << "usage: run <cubin> <outdir> <family> <sq> <sk> <nh> <nb> <g>[,<g>...] <seed>\n";
        return 2;
    }
    const std::string cubin = argv[1], out = argv[2], fam = argv[3];
    const unsigned sq = std::stoul(argv[4]), sk = std::stoul(argv[5]), nh = std::stoul(argv[6]), nb = std::stoul(argv[7]);
    const std::vector<unsigned> grids = parseList(argv[8]);
    const std::uint64_t seed = std::stoull(argv[9]);
    const unsigned qb = (sq + 255) / 256, tiles = qb * nh * nb;
    if (grids.empty() || sq == 0 || sk == 0 || nh == 0 || nb == 0) throw std::runtime_error("empty size");
    // Contract fields stated on sizes: schedule (tiles + g <= 2^31) and rows (256 qb <= 2^31); Values.keys
    for (unsigned g : grids)
        if (std::uint64_t(tiles) + g > (std::uint64_t(1) << 31)) throw std::runtime_error("Contract.schedule");
    if (std::uint64_t(qb) * 256 > (std::uint64_t(1) << 31) || sk > (1u << 20)) throw std::runtime_error("Contract.rows or Values.keys");

    Device gpu;
    CUmodule module{};
    CUfunction kernel{};
    CUDA(cuModuleLoad(&module, cubin.c_str()));
    CUDA(cuModuleGetFunction(&kernel, module, kEntry));
    CUDA(cuFuncSetAttribute(kernel, CU_FUNC_ATTRIBUTE_MAX_DYNAMIC_SHARED_SIZE_BYTES, kDyn));
    int regs{}, local{}, statics{}, maxThreads{};
    CUDA(cuFuncGetAttribute(&regs, CU_FUNC_ATTRIBUTE_NUM_REGS, kernel));
    CUDA(cuFuncGetAttribute(&local, CU_FUNC_ATTRIBUTE_LOCAL_SIZE_BYTES, kernel));
    CUDA(cuFuncGetAttribute(&statics, CU_FUNC_ATTRIBUTE_SHARED_SIZE_BYTES, kernel));
    CUDA(cuFuncGetAttribute(&maxThreads, CU_FUNC_ATTRIBUTE_MAX_THREADS_PER_BLOCK, kernel));
    if (maxThreads < int(kThreads)) throw std::runtime_error("function allows fewer than 512 threads");

    // inputs
    const std::size_t nQ = std::size_t(sq) * kDim * nh * nb, nKV = std::size_t(sk) * kDim * nh * nb;
    std::vector<std::uint16_t> hq(nQ), hk(nKV), hv(nKV);
    const auto fill = [&](std::vector<std::uint16_t>& host, unsigned t, unsigned rows) {
        parallelFor(std::size_t(nb) * nh * rows, 32, [&](std::size_t lo, std::size_t hi) {
            for (std::size_t idx = lo; idx < hi; ++idx) {
                const unsigned b = unsigned(idx / (std::size_t(nh) * rows)), h = unsigned(idx / rows % nh),
                               r = unsigned(idx % rows);
                for (unsigned k = 0; k < kDim; ++k) host[at(rows, nh, b, h, r, k)] = element(fam, seed, t, b, h, r, k, sk);
            }
        });
    };
    if (fam.rfind("file:", 0) == 0) {  // captured inputs (capture.py): q.u16, k.u16, v.u16 in this layout and these sizes
        const std::string src = fam.substr(5);
        hq = readArray<std::uint16_t>(src + "/q.u16", nQ);
        hk = readArray<std::uint16_t>(src + "/k.u16", nKV);
        hv = readArray<std::uint16_t>(src + "/v.u16", nKV);
    } else {
        fill(hq, Q, sq);
        fill(hk, K, sk);
        fill(hv, V, sk);
    }

    CUdeviceptr dq{}, dk{}, dv{}, oAlloc{}, lAlloc{};
    CUDA(cuMemAlloc(&dq, nQ * 2));
    CUDA(cuMemAlloc(&dk, nKV * 2));
    CUDA(cuMemAlloc(&dv, nKV * 2));
    CUDA(cuMemcpyHtoD(dq, hq.data(), nQ * 2));
    CUDA(cuMemcpyHtoD(dk, hk.data(), nKV * 2));
    CUDA(cuMemcpyHtoD(dv, hv.data(), nKV * 2));
    // LSE: Contract.launch's packed (batch, head, row) layout, head stride sq; FA4E_LSE_PAD=p (a coverage probe, a launch
    // Contract.lse admits but not Contract.launch's) pads each head to sq + p rows, which must stay sentinel
    const char* padEnv = std::getenv("FA4E_LSE_PAD");
    const unsigned pad = padEnv ? unsigned(std::stoul(padEnv)) : 0;
    const std::size_t nL = std::size_t(sq) * nh * nb, nLp = std::size_t(sq + pad) * nh * nb;
    const std::size_t oBytes = nQ * 2 + 2 * kGuard, lBytes = nLp * 4 + 2 * kGuard;
    CUDA(cuMemAlloc(&oAlloc, oBytes));
    CUDA(cuMemAlloc(&lAlloc, lBytes));
    const CUdeviceptr dO = oAlloc + kGuard, dL = lAlloc + kGuard;

    // tensor maps (Contract.tensor at the 128-byte swizzle) and parameters (Contract.launch)
    alignas(64) std::array<CUtensorMap, 4> maps{};
    const std::array<CUdeviceptr, 4> base{dq, dk, dv, dO};
    const std::array<unsigned, 4> rows{sq, sk, sk, sq};
    for (unsigned t = 0; t < 4; ++t) {
        const cuuint64_t dims[4]{kDim, rows[t], nh, nb};
        const cuuint64_t strides[3]{kDim * 2, std::uint64_t(rows[t]) * kDim * 2, std::uint64_t(rows[t]) * nh * kDim * 2};
        const cuuint32_t box[4]{64, 128, 1, 1}, elem[4]{1, 1, 1, 1};
        CUDA(cuTensorMapEncodeTiled(&maps[t], CU_TENSOR_MAP_DATA_TYPE_FLOAT16, 4, reinterpret_cast<void*>(base[t]), dims,
                                    strides, box, elem, CU_TENSOR_MAP_INTERLEAVE_NONE, CU_TENSOR_MAP_SWIZZLE_128B,
                                    CU_TENSOR_MAP_L2_PROMOTION_L2_128B, CU_TENSOR_MAP_FLOAT_OOB_FILL_NONE));
    }
    alignas(64) std::array<std::array<unsigned char, 128>, 18> param{};
    const auto put = [&](unsigned i, unsigned off, const void* src, unsigned n) {
        if (off + n > kParamSize[i]) throw std::runtime_error("parameter overflow");
        std::memcpy(param[i].data() + off, src, n);
    };
    const std::uint64_t lsePtr = dL, hStride = sq + pad, bStride = std::uint64_t(sq + pad) * nh;
    const float scale = hostScale();
    const Divider dq_ = divider(qb), dh_ = divider(nh);
    checkDivider(dq_);
    checkDivider(dh_);
    put(0, 0, &sq, 4);
    put(1, 0, &sk, 4);
    put(4, 0, &lsePtr, 8);
    put(4, 24, &hStride, 8);
    put(4, 32, &bStride, 8);
    for (unsigned t = 0; t < 4; ++t) put(5 + t, 0, &maps[t], 128);
    put(9, 0, &scale, 4);
    put(12, 0, &dq_, 12);
    put(14, 0, &dh_, 12);
    put(16, 0, &tiles, 4);
    std::array<void*, 18> args{};
    for (unsigned i = 0; i < 18; ++i) args[i] = param[i].data();

    std::vector<std::uint16_t> o0, oNow(oBytes / 2);
    std::vector<std::uint32_t> l0, lNow(lBytes / 4);
    std::ostringstream meta;
    meta << "family=" << fam << "\nsq=" << sq << "\nsk=" << sk << "\nnh=" << nh << "\nnb=" << nb << "\nseed=" << seed
         << "\nqb=" << qb << "\ntiles=" << tiles << "\nscale_bits=0x" << std::hex << bitsOf(scale) << std::dec
         << "\nscale=" << std::setprecision(9) << scale << "\nregs=" << regs << "\nlocal_bytes=" << local
         << "\nstatic_smem=" << statics << "\ndivider_qb=" << dq_.n << ',' << dq_.mult << ',' << int(dq_.s1) << ','
         << int(dq_.s2) << "\ndivider_nh=" << dh_.n << ',' << dh_.mult << ',' << int(dh_.s1) << ',' << int(dh_.s2)
         << "\nlse_pad=" << pad << '\n';
    std::vector<std::uint16_t> back;
    const auto inputsKept = [&](CUdeviceptr d, const std::vector<std::uint16_t>& host) {  // the kernel writes no input
        back.resize(host.size());
        CUDA(cuMemcpyDtoH(back.data(), d, host.size() * 2));
        return back == host;
    };
    int status = 0;
    for (std::size_t gi = 0; gi < grids.size(); ++gi) {
        const unsigned g = grids[gi];
        CUDA(cuMemsetD16(oAlloc, kSentO, oBytes / 2));
        CUDA(cuMemsetD32(lAlloc, kSentL, lBytes / 4));
        CUevent e0{}, e1{};
        CUDA(cuEventCreate(&e0, CU_EVENT_DEFAULT));
        CUDA(cuEventCreate(&e1, CU_EVENT_DEFAULT));
        CUDA(cuEventRecord(e0, gpu.stream));
        CUDA(cuLaunchKernel(kernel, g, 1, 1, kThreads, 1, 1, kDyn, gpu.stream, args.data(), nullptr));
        CUDA(cuEventRecord(e1, gpu.stream));
        gpu.wait();
        float ms{};
        CUDA(cuEventElapsedTime(&ms, e0, e1));
        CUDA(cuMemcpyDtoH(oNow.data(), oAlloc, oBytes));
        CUDA(cuMemcpyDtoH(lNow.data(), lAlloc, lBytes));
        std::size_t guardO = 0, guardL = 0;
        for (std::size_t i = 0; i < kGuard / 2; ++i) guardO += (oNow[i] != kSentO) + (oNow[oNow.size() - 1 - i] != kSentO);
        for (std::size_t i = 0; i < kGuard / 4; ++i) guardL += (lNow[i] != kSentL) + (lNow[lNow.size() - 1 - i] != kSentL);
        std::vector<std::uint16_t> o(oNow.begin() + kGuard / 2, oNow.end() - kGuard / 2);
        std::vector<std::uint32_t> l(nL);  // dense (batch, head, row); a padded head's pad rows count as guard words
        for (std::size_t bh = 0; bh < std::size_t(nh) * nb; ++bh)
            for (unsigned r = 0; r < sq + pad; ++r) {
                const std::uint32_t w = lNow[kGuard / 4 + bh * (sq + pad) + r];
                if (r < sq) l[bh * sq + r] = w;
                else guardL += w != kSentL;
            }
        const bool kept = inputsKept(dq, hq) && inputsKept(dk, hk) && inputsKept(dv, hv);
        meta << "g" << gi << "=" << g << "\ng" << gi << "_ms=" << ms << "\ng" << gi << "_guard_o=" << guardO << "\ng" << gi
             << "_guard_lse=" << guardL << "\ng" << gi << "_inputs_kept=" << kept << '\n';
        if (guardO || guardL || !kept) status = 3;
        if (gi == 0) {
            o0 = std::move(o);
            l0 = std::move(l);
        } else {
            std::size_t dO_ = 0, dL_ = 0;
            for (std::size_t i = 0; i < o0.size(); ++i) dO_ += o0[i] != o[i];
            for (std::size_t i = 0; i < l0.size(); ++i) dL_ += l0[i] != l[i];
            meta << "g" << gi << "_diff_o=" << dO_ << "\ng" << gi << "_diff_lse=" << dL_ << '\n';
            if (dO_ || dL_) status = 3;
        }
        CUDA(cuEventDestroy(e0));
        CUDA(cuEventDestroy(e1));
    }
    writeArray(out + "/q.u16", hq);
    writeArray(out + "/k.u16", hk);
    writeArray(out + "/v.u16", hv);
    writeArray(out + "/o.u16", o0);
    writeArray(out + "/lse.u32", l0);
    meta << "run_status=" << status << '\n';
    std::ofstream(out + "/meta.txt") << meta.str();
    std::cout << meta.str();
    CUDA(cuMemFree(dq));
    CUDA(cuMemFree(dk));
    CUDA(cuMemFree(dv));
    CUDA(cuMemFree(oAlloc));
    CUDA(cuMemFree(lAlloc));
    CUDA(cuModuleUnload(module));
    return status;
}
