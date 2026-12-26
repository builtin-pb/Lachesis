// harness MODULE PLAN JIT: MODULE is a cubin, or PTX for the driver's JIT, whose cubin goes to JIT. One stream: (K0,) K1, the middles, K3; every memory on one GPU.
// Plan: NAME K1 MIDDLES K3 EARLY REDS | HOST WIDE MIDWIDE HOLD LIMIT LAUNCHES. MIDDLES: m_* of probe.cu, comma-separated, or -. EARLY: a
// letter for each launch after K1, a if it has the attribute (programmatic stream serialization), o if not. REDS: K1's reductions, all
// its threads together. WIDE, MIDWIDE: K1 and the middles have a CTA for each SM, or one. HOLD, LIMIT: cycles. HOST: now, the launches
// one after another; queued, behind K0, so that all are queued before K1 starts; late, the middles once K1 runs, K3 15 ms later (a time
// slice of a shared GPU, so that they have come and gone); asked,
// the same, the host asking the stream meanwhile whether it has ended; memset, as late, with a memset of one word before K3; graph, the
// launches captured into a graph and that launched; graphset, with the memset too; again, one graph launched every time, updated between.
// The rows between two blank lines alternate launch by launch.
#include "../common/driver.hpp"
#include <algorithm>
#include <cstdint>
#include <sstream>

using u32 = std::uint32_t; using u64 = std::uint64_t;
struct Args { CUdeviceptr rows, other, count, host, rec; u32 round, old, started, finished, lines, reds, reduced, hold, limit, zero, dry; };
struct Rec { u64 met, unmet, begin1, stored1, middles, middleEarly, ended2, start3, back3, early, still, lines, old, odd, waited, lost, few; };
struct Row { std::string name, k1, middles, k3, early, host; u32 reds, wide, midwide, hold, limit, launches, ended, edges; std::vector<std::string> kernels; CUgraphExec exec; };
constexpr u32 LINE = 128, ROWS = 256, THREADS = 256, MAXROWS = 64;

int main(int argc, char** argv) {
    if (argc != 4) { std::cerr << "harness MODULE PLAN JIT\n"; return 2; }
    std::vector<Row> rows; std::ifstream plan(argv[2]); std::string text;
    while (std::getline(plan, text)) {
        std::istringstream in(text); Row r{};
        if (in >> r.name) {
            if (!(in >> r.k1 >> r.middles >> r.k3 >> r.early >> r.reds >> r.host >> r.wide >> r.midwide >> r.hold >> r.limit >> r.launches)) { std::cerr << "bad plan: " << text << '\n'; return 2; }
            r.kernels = {"k1_" + r.k1}; std::istringstream m(r.middles); std::string k;
            while (std::getline(m, k, ',')) if (k != "-") r.kernels.push_back("m_" + k);
            r.kernels.push_back("k3_" + r.k3);
            if (r.early.size() + 1 != r.kernels.size()) { std::cerr << "bad plan: " << text << '\n'; return 2; }
        }
        rows.push_back(r);
    }
    Device gpu; const CUmodule mod = loadProbe(argv[1], argv[3]);
    const u32 sms = gpu.sms, lines = sms * ROWS; CUdeviceptr mem, other, count;
    CUDA(cuMemAlloc(&mem, std::size_t(lines) * LINE)); CUDA(cuMemAlloc(&other, std::size_t(sms) * THREADS * LINE)); CUDA(cuMemAlloc(&count, 4 * LINE));
    CUDA(cuMemsetD32(mem, 0, std::size_t(lines) * LINE / 4)); CUDA(cuMemsetD32(count, 0, 4 * LINE / 4));
    volatile u32* begun; CUdeviceptr begunAt; CUDA(cuMemHostAlloc((void**)&begun, 4096, CU_MEMHOSTALLOC_DEVICEMAP)); CUDA(cuMemHostGetDevicePointer(&begunAt, (void*)begun, 0)); *begun = 0;
    u32 round = 0, started = 0, finished = 0, reduced = 0, held = 0;                                     // held: the value the rows hold
    auto launch = [&](const std::string& name, const Args& a, u32 ctas, u32 threads, bool early) {
        CUfunction f; CUDA(cuModuleGetFunction(&f, mod, name.c_str())); void* args[]{const_cast<Args*>(&a)};
        CUlaunchConfig c{}; c.gridDimX = ctas; c.blockDimX = threads; c.gridDimY = c.gridDimZ = c.blockDimY = c.blockDimZ = 1; c.hStream = gpu.stream;
        CUlaunchAttribute attr{}; attr.id = CU_LAUNCH_ATTRIBUTE_PROGRAMMATIC_STREAM_SERIALIZATION; attr.value.programmaticStreamSerializationAllowed = 1;
        if (early) { c.attrs = &attr; c.numAttrs = 1; }
        // One split of the SMs' memory between shared memory and L1 for every kernel: an SM running K1 would not change it, and K3 would not start (T1810).
        CUDA(cuFuncSetAttribute(f, CU_FUNC_ATTRIBUTE_PREFERRED_SHARED_MEMORY_CARVEOUT, 50));
        if (name.rfind("k3_", 0) == 0) { c.sharedMemBytes = 128 + ROWS * LINE; CUDA(cuFuncSetAttribute(f, CU_FUNC_ATTRIBUTE_MAX_DYNAMIC_SHARED_SIZE_BYTES, c.sharedMemBytes)); }
        CUDA(cuLaunchKernelEx(&c, f, args, nullptr));
    };
    auto finish = [&](const Row& r) {
        CUDA(cuEventRecord(gpu.done, gpu.stream)); CUresult rc; const auto deadline = std::chrono::steady_clock::now() + std::chrono::seconds(20);
        while ((rc = cuEventQuery(gpu.done)) == CUDA_ERROR_NOT_READY) if (std::chrono::steady_clock::now() > deadline) { std::cerr << "WATCHDOG " << r.name << '\n'; std::_Exit(124); }
        CUDA(rc);
    };
    auto program = [&](Row& r, const Args& a) {
        const bool graph = r.host[0] == 'g' || r.host == "again", late = !a.dry && (r.host == "late" || r.host == "asked" || r.host == "memset");
        auto until = [&](auto done) { for (const auto t = std::chrono::steady_clock::now(); !done(std::chrono::steady_clock::now() - t);) {} };
        if (r.host == "queued") { Args b = a; b.limit = 400000; launch("k0", b, 1, 1, false); }
        if (graph) CUDA(cuStreamBeginCapture(gpu.stream, CU_STREAM_CAPTURE_MODE_GLOBAL));
        for (std::size_t k = 0; k < r.kernels.size(); ++k) {
            const bool k1 = !k, k3 = k + 1 == r.kernels.size();
            if (k3 && late) until([&](auto t) { if (r.host == "asked") r.ended += cuStreamQuery(gpu.stream) == CUDA_SUCCESS; return t > std::chrono::milliseconds(15); });
            if (k3 && (r.host == "memset" || r.host == "graphset")) CUDA(cuMemsetD32Async(count + 3 * LINE, 0, 1, gpu.stream));
            launch(r.kernels[k], a, (k1 && !r.wide) || (!k1 && !k3 && !r.midwide) ? 1 : sms, k3 ? 32 : THREADS, !k1 && r.early[k - 1] == 'a');
            if (k1 && late) until([&](auto t) { return *begun == a.round || t > std::chrono::seconds(1); });
        }
        CUgraph g{};
        if (graph) {
            CUDA(cuStreamEndCapture(gpu.stream, &g));
            if (r.exec) { CUgraphExecUpdateResultInfo how{}; CUDA(cuGraphExecUpdate(r.exec, g, &how)); } else CUDA(cuGraphInstantiate(&r.exec, g, 0));
            std::size_t n = 0; CUDA(cuGraphGetEdges(g, nullptr, nullptr, nullptr, &n)); std::vector<CUgraphNode> from(n), to(n); std::vector<CUgraphEdgeData> how(n);
            if (n) CUDA(cuGraphGetEdges(g, from.data(), to.data(), how.data(), &n));
            r.edges = n * 10; for (auto& e : how) r.edges += e.type == CU_GRAPH_DEPENDENCY_TYPE_PROGRAMMATIC;
            CUDA(cuGraphLaunch(r.exec, gpu.stream));
        }
        finish(r);
        if (graph) { CUDA(cuGraphDestroy(g)); if (r.host != "again") { CUDA(cuGraphExecDestroy(r.exec)); r.exec = nullptr; } }
    };
    for (std::size_t first = 0, last; first < rows.size(); first = last + 1) {
        last = first; while (last < rows.size() && !rows[last].name.empty()) ++last;
        if (last == first) continue;
        if (last - first > MAXROWS) { std::cerr << "group too long\n"; return 2; }
        const std::size_t n = last - first; const u32 launches = rows[first].launches; const std::size_t bytes = n * launches * sizeof(Rec);
        CUdeviceptr recs; CUDA(cuMemAlloc(&recs, bytes)); CUDA(cuMemsetD8(recs, 0, bytes)); CUDA(cuCtxSynchronize());
        // Each kernel once doing nothing: the driver loads code at a kernel's first launch and may then hold back a second kernel.
        Args dry{}; dry.dry = 1; for (std::size_t i = first; i < last; ++i) program(rows[i], dry);
        launch("check", dry, sms, 32, false); finish(rows[first]);
        const auto begin = std::chrono::steady_clock::now();
        for (u32 l = 0; l < launches; ++l) for (std::size_t i = first; i < last; ++i) {
            Row& r = rows[i]; const u32 threads = (r.wide ? sms : 1) * THREADS, reds = r.reds / threads; reduced += reds * threads; started += sms; finished += (r.wide ? sms : 1) * THREADS / 32; ++round;
            const Args a{mem, other, count, begunAt, recs + ((i - first) * launches + l) * sizeof(Rec), round, held, started, finished, lines, reds, reduced, r.hold, r.limit, 0, 0};
            program(r, a); held = round;
            if (r.k3.find("STORE") != std::string::npos) { launch("check", a, sms, 32, false); finish(r); CUDA(cuMemsetD32(mem, held, std::size_t(lines) * LINE / 4)); CUDA(cuCtxSynchronize()); }
        }
        const double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - begin).count();
        std::vector<Rec> all(n * launches); CUDA(cuMemcpyDtoH(all.data(), recs, bytes)); CUDA(cuMemFree(recs)); for (std::size_t i = first; i < last; ++i) if (rows[i].exec) CUDA(cuGraphExecDestroy(rows[i].exec));
        for (std::size_t i = 0; i < n; ++i) {
            const Row& r = rows[first + i]; Rec t{}; u32 together = 0, early = 0, still = 0, old = 0, lost = 0, few = 0; std::vector<double> start, back, waited, after;
            for (u32 l = 0; l < launches; ++l) {
                const Rec& x = all[i * launches + l];
                for (u64 Rec::*f : {&Rec::middles, &Rec::middleEarly, &Rec::early, &Rec::still, &Rec::lines, &Rec::old, &Rec::odd, &Rec::lost}) t.*f += x.*f;
                together += x.met && !x.unmet; early += x.early > 0; still += x.still > 0; old += x.old > 0; lost += x.lost > 0; few += x.few > 0;
                start.push_back((double(~x.start3) - double(~x.begin1)) / 1000); back.push_back((double(~x.back3) - double(x.stored1)) / 1000); waited.push_back(double(x.waited) / sms);
            }
            for (u32 l = 0; l < launches; ++l) { const Rec& x = all[i * launches + l]; after.push_back(x.ended2 ? (double(~x.start3) - double(x.ended2)) / 1000 : 0); }
            auto at = [](std::vector<double>& v, double q) { std::sort(v.begin(), v.end()); return v[std::size_t(q * (v.size() - 1))]; };
            std::cout << r.name << " k1=" << r.k1 << " middles=" << r.middles << " k3=" << r.k3 << " early=" << r.early << " reds=" << r.reds << " host=" << r.host << " wide=" << r.wide << r.midwide << " hold=" << r.hold << " edges=" << r.edges << " ended=" << r.ended
                      << " launches=" << launches << " together=" << together << " returned_early=" << early << " still_after=" << still << " old_launches=" << old << " lost_launches=" << lost << " few_launches=" << few
                      << " lines=" << t.lines << " old=" << t.old << " odd=" << t.odd << " lost=" << t.lost << " middles_seen=" << t.middles << " middles_early=" << t.middleEarly
                      << " start3_us=" << at(start, .01) << ',' << at(start, .5) << ',' << at(start, .99) << " after2_us=" << at(after, .01) << ',' << at(after, .5) << ',' << at(after, .99) << " back3_us=" << at(back, .01) << ',' << at(back, .5) << ',' << at(back, .99) << " waited=" << at(waited, .5) << '\n';
        }
        std::cout << "group " << sec << " s\n" << std::endl;
    }
}
