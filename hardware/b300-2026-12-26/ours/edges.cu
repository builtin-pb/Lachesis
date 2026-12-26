// PTX S:7284–7316,28632–28652. A writes one plain and one strong word per
// thread after T2050's reduction flood. B (if present) publishes its own
// marker. C reads A and, where present, B. Fresh storage image each trial.
// For early launches, distinguish a read before the wait from a program
// that omits the wait entirely. The latter is a diagnostic only.
#include "common.cuh"
#include <vector>

using U = unsigned;
constexpr U lanes = 128;
enum Signal { Exit, Trigger, Cta, Gpu, Sys, Again, Mixed, ReleaseFlag, RelaxedFlag, Premature };
enum Read { Ordinary, Before, After, Omit, Poll, Silent, LateTrigger };
enum Path { Stream, Event, Query, Independent, Graph, Free, Reverse,
            Chain, Fork, Join, PDL, EarlyChain, EarlyFork, Begun, EarlyJoin, MixedJoin };

struct Sample { U tag, plain, strong, count, tail, middle; };
struct Args {
    U *plain, *strong, *count, *tail, *middle;
    Sample *out;
    U tag, adds;
};
struct Totals {
    unsigned long long checked{}, old{}, oldStrong{}, shortCount{}, beforeTail{},
                       beforeB{}, oldCTA0{}, other{}, timeouts{};
    void record(Sample v, U tag, U sum, bool poll, bool cta0) {
        if (v.tag != tag) { ++other; return; }
        if (poll && v.tail != tag) { ++timeouts; return; }
        ++checked;
        old += v.plain == 0;
        oldStrong += v.strong == 0;
        shortCount += v.count < sum;
        beforeTail += v.tail == 0;
        oldCTA0 += cta0 && v.tail == 0;
        beforeB += v.middle == 0;
        other += (v.plain && v.plain != tag) || (v.strong && v.strong != tag) ||
                 (v.tail && v.tail != tag) || (v.middle && v.middle != tag) || v.count > sum;
    }
    void print(const char *name, const char *arm) const {
        printf("edges %s arm=%s checked=%llu plain_old=%llu strong_old=%llu red_short=%llu "
               "tail_old=%llu cta0_tail_old=%llu B_old=%llu other=%llu poll_timeouts=%llu\n",
               name, arm, checked, old, oldStrong, shortCount, beforeTail, oldCTA0,
               beforeB, other, timeouts);
    }
};

__device__ void spin(U n) { U t = clock(); while (U(clock()) - t < n) {} }
__device__ U load(U *p) {
    U v;
    asm volatile("ld.relaxed.sys.global.u32 %0, [%1];" : "=r"(v) : "l"(__cvta_generic_to_global(p)) : "memory");
    return v;
}
__device__ void put(U *p, U v) {
    asm volatile("st.relaxed.sys.global.u32 [%0], %1;" :: "l"(__cvta_generic_to_global(p)), "r"(v) : "memory");
}
__device__ void signal() { asm volatile("griddepcontrol.launch_dependents;" ::: "memory"); }
__device__ void wait_grid() { asm volatile("griddepcontrol.wait;" ::: "memory"); }

template<Signal S>
__global__ void writer(Args a) {
    const U b = blockIdx.x, i = (b * lanes + threadIdx.x) * 32;
    if constexpr (S == Again) {
        if (!threadIdx.x) signal();
        __syncthreads();
        spin(80000);
    }
    constexpr bool flags = S == ReleaseFlag || S == RelaxedFlag || S == Premature;
    if constexpr (S == Premature) {
        if (!threadIdx.x) put(a.tail + b * 32, a.tag);
        __syncthreads();
        spin(300000);
    }
    // One counter as in T2050. A flag publishes only its own CTA, so
    // use a separate counter per CTA for the three polling variants.
    U *counter = a.count + (flags ? b : 0);
    #pragma unroll 1
    for (U j = 0; j < a.adds; ++j)
        asm volatile("red.relaxed.gpu.global.add.u32 [%0], 1;" :: "l"(__cvta_generic_to_global(counter)) : "memory");
    asm volatile("st.global.u32 [%0], %1;" :: "l"(__cvta_generic_to_global(a.plain + i)), "r"(a.tag) : "memory");
    put(a.strong + i, a.tag);
    __syncthreads();
    if (threadIdx.x) return;
    if constexpr (S == Gpu || S == Again) asm volatile("fence.release.gpu;" ::: "memory");
    if constexpr (S == Sys) asm volatile("fence.release.sys;" ::: "memory");
    if constexpr (S == Cta) asm volatile("fence.release.cta;" ::: "memory");
    if constexpr (S == Premature) return;
    if constexpr (S == ReleaseFlag || S == RelaxedFlag) {
        if constexpr (S == ReleaseFlag)
            asm volatile("st.release.gpu.global.u32 [%0], %1;" :: "l"(__cvta_generic_to_global(a.tail + b * 32)), "r"(a.tag) : "memory");
        else
            asm volatile("st.relaxed.gpu.global.u32 [%0], %1;" :: "l"(__cvta_generic_to_global(a.tail + b * 32)), "r"(a.tag) : "memory");
        return;
    }
    if constexpr (S != Exit) {
        if (S != Mixed || b != 0) signal();
        spin(S == Mixed && b ? 300000 : 100000);
    }
    put(a.tail + b * 32, a.tag);   // after any release and trigger
}

// B reads A too, except in a join, where it is an independent producer.
// In the early chain B lets C start before waiting for A itself.
template<Read R, bool B = false, bool Relay = false, bool Source = false>
__global__ void reader(Args a) {
    if constexpr (Relay) signal();
    const U b = (blockIdx.x + 1) % gridDim.x, i = b * lanes + threadIdx.x;
    if constexpr (!Source) {
        if constexpr (R == After) wait_grid();
        U t = 0;
        if constexpr (R == Poll) {
            const U start = clock();
            do {
                asm volatile("ld.acquire.gpu.global.u32 %0, [%1];" : "=r"(t) :
                             "l"(__cvta_generic_to_global(a.tail + b * 32)) : "memory");
            } while (t != a.tag && U(clock()) - start < 2000000);
        }
        if constexpr (R == Poll) {
            if (t != a.tag) {
                a.out[i] = {a.tag, 0, 0, 0, t, 0};
                return;
            }
        }
        U p;
        asm volatile("ld.global.u32 %0, [%1];" : "=r"(p) : "l"(__cvta_generic_to_global(a.plain + i * 32)) : "memory");
        U s = load(a.strong + i * 32);
        U c = load(a.count + (R == Poll ? b : 0));
        if constexpr (R != Poll) t = load(a.tail + b * 32);
        U z = B || !a.middle ? a.tag : load(a.middle + b * 32);
        a.out[i + (B ? gridDim.x * lanes : 0)] = {a.tag, p, s, c, t, z};
        if constexpr (R == Before) wait_grid();
    }
    if constexpr (B) {
        if (!threadIdx.x) { spin(Source && Relay ? 2400000 : 80000); put(a.middle + b * 32, a.tag); }
    }
}

using Kernel = void (*)(Args);
struct Row {
    const char *name;
    Path path;
    Kernel w, r;
    bool remote = false;
    Totals c{}, b{};
};

static void launch(Kernel k, Args a, U n, cudaStream_t s, bool early = false, bool remote = false) {
    cudaLaunchConfig_t cfg{};
    cfg.gridDim = dim3(n);
    cfg.blockDim = dim3(lanes);
    cfg.stream = s;
    cudaLaunchAttribute attr[2]{};
    cfg.attrs = attr;
    if (early) {
        auto &v = attr[cfg.numAttrs++];
        v.id = cudaLaunchAttributeProgrammaticStreamSerialization;
        v.val.programmaticStreamSerializationAllowed = 1;
    }
    if (remote) {
        auto &v = attr[cfg.numAttrs++];
        v.id = cudaLaunchAttributeMemSyncDomain;
        v.val.memSyncDomain = cudaLaunchMemSyncDomainRemote;
    }
    CUDA(cudaLaunchKernelEx(&cfg, k, a));
}

static void graph(Row &r, Args a, U n, cudaStream_t s) {
    cudaGraph_t g;
    CUDA(cudaGraphCreate(&g, 0));
    cudaGraphEdgeData by[2]{};
    cudaGraphEdgeData early{};
    early.from_port = r.path == Begun ? cudaGraphKernelNodePortLaunchCompletion
                                     : cudaGraphKernelNodePortProgrammatic;
    early.type = cudaGraphDependencyTypeProgrammatic;
    if (r.path == EarlyFork || r.path == Begun || r.path == EarlyJoin) by[0] = early;
    if (r.path == EarlyJoin || r.path == MixedJoin) by[1] = early;
    auto node = [&](Kernel k, cudaGraphNode_t *on = nullptr, U count = 0) {
        cudaGraphNodeParams p{};
        void *args[] = {&a};
        p.type = cudaGraphNodeTypeKernel;
        p.kernel.func = reinterpret_cast<void *>(k);
        p.kernel.gridDim = dim3(n);
        p.kernel.blockDim = dim3(lanes);
        p.kernel.kernelParams = args;
        cudaGraphNode_t x;
#if CUDART_VERSION < 13000
        CUDA(cudaGraphAddNode_v2(&x, g, on, count ? by : nullptr, count, &p));
#else
        CUDA(cudaGraphAddNode(&x, g, on, count ? by : nullptr, count, &p));
#endif
        return x;
    };
    cudaGraphNode_t on[2];
    if (r.path == Reverse) {
        on[0] = node(r.r);
        node(r.w, on, 1);
    } else {
        on[0] = node(r.w);
        if (r.path == Join || r.path == MixedJoin || r.path == EarlyJoin) {
            on[1] = node(r.path == Join ? reader<Ordinary, true, false, true>
                                        : reader<Ordinary, true, true, true>);
            node(r.r, on, 2);
        } else if (r.path == Free) {
            node(r.r);
        } else {
            if (r.path == Chain || r.path == Fork || r.path == EarlyFork) {
                Kernel b = r.path == EarlyFork ? reader<Before, true> : reader<Ordinary, true>;
                on[1] = node(b, on, 1);
            }
            node(r.r, on + (r.path == Chain), 1);
        }
    }
    cudaGraphExec_t exec;
    CUDA(cudaGraphInstantiate(&exec, g, 0));
    CUDA(cudaGraphLaunch(exec, s));
    CUDA(cudaGraphExecDestroy(exec));
    CUDA(cudaGraphDestroy(g));
}

// Use a constant symbol for the bit, as in handoff-constant-*. A bounded
// poll records a missed handshake without leaving a GPU in a deadlock.
__constant__ U bit = 1;
__global__ void poll_first(U *flag, U *heard, Read r) {
    if (r == Before || r == After) signal();
    const U start = clock();
    U x;
    do {
        asm volatile("ld.acquire.gpu.global.u32 %0, [%1];" : "=r"(x) : "l"(flag) : "memory");
    } while (x != bit && U(clock()) - start < 2000000u);
    *heard = x;
    if (r == LateTrigger) signal();
}
template<Read R>
__global__ void send_bit(U *flag) {
    if constexpr (R == After) wait_grid();
    asm volatile("st.release.gpu.global.u32 [%0], %1;" :: "l"(flag), "r"(bit) : "memory");
    if constexpr (R == Before) wait_grid();
}
static bool progress(cudaStream_t stream, U *words, int rounds) {
    cudaLaunchAttribute attr{};
    attr.id = cudaLaunchAttributeProgrammaticStreamSerialization;
    attr.val.programmaticStreamSerializationAllowed = 1;
    cudaLaunchConfig_t cfg{};
    cfg.gridDim = cfg.blockDim = dim3(1);
    cfg.stream = stream;
    cfg.numAttrs = 1;
    cfg.attrs = &attr;
    bool ok = true;
    for (Read r : {Ordinary, Before, After, Silent, LateTrigger}) {
        Count c;
        for (int k = 0; k < rounds; ++k) {
            CUDA(cudaMemsetAsync(words, 0, 2*sizeof(U), stream));
            if (r == Ordinary) send_bit<Ordinary><<<1,1,0,stream>>>(words);
            poll_first<<<1,1,0,stream>>>(words, words + 1, r);
            if (r != Ordinary) {
                auto send = r == After ? send_bit<After> : send_bit<Before>;
                CUDA(cudaLaunchKernelEx(&cfg, send, words));
            }
            U host[2];
            CUDA(cudaMemcpyAsync(host, words, sizeof host, cudaMemcpyDeviceToHost, stream));
            CUDA(cudaStreamSynchronize(stream));
            if (host[0] != 1) return false;
            c.add(host[1], 1);
        }
        c.print("constant-poll", r == After ? "wait-cycle" : r == Before ? "may-overlap" :
                r == Silent ? "silent" : r == LateTrigger ? "late-trigger" : "prior");
        if (r == After) ok &= c.fired();
        if (r == Before) ok &= c.total > c.stale + c.other;
        if (r == Ordinary) ok &= !c.stale && !c.other;
    }
    return ok;
}

int main(int argc, char **argv) {
    const int rounds = argc > 1 ? atoi(argv[1]) : 128;
    int driver, domains;
    cudaDeviceProp prop{};
    CUDA(cudaGetDeviceProperties(&prop, 0));
    CUDA(cudaDriverGetVersion(&driver));
    CUDA(cudaDeviceGetAttribute(&domains, cudaDevAttrMemSyncDomainCount, 0));
    const U n = prop.multiProcessorCount, size = n * lanes, adds = 1024, sum = size * adds;
    printf("edges device=%s driver_api=%d domains=%d CTAs=%u lanes=%u adds=%u rounds=%d\n",
           prop.name, driver, domains, n, lanes, adds, rounds);
    cudaStream_t s, t;
    cudaEvent_t e;
    CUDA(cudaStreamCreateWithFlags(&s, cudaStreamNonBlocking));
    CUDA(cudaStreamCreateWithFlags(&t, cudaStreamNonBlocking));
    CUDA(cudaEventCreateWithFlags(&e, cudaEventDisableTiming));
    // S,E,U,G,T,F. reverse is a deterministic detector, independent and
    // graph-free remove the edge without forcing the reader to go first.
    std::vector<Row> rows = {
        {"reverse", Reverse, writer<Exit>, reader<Ordinary>},
        {"stream", Stream, writer<Exit>, reader<Ordinary>},
        {"event", Event, writer<Exit>, reader<Ordinary>},
        {"query-success", Query, writer<Exit>, reader<Ordinary>},
        {"independent", Independent, writer<Exit>, reader<Ordinary>},
        {"flag-before-data", Independent, writer<Premature>, reader<Poll>},
        {"flag-release-acquire", Independent, writer<ReleaseFlag>, reader<Poll>},
        {"flag-relaxed-acquire", Independent, writer<RelaxedFlag>, reader<Poll>},
        {"graph", Graph, writer<Exit>, reader<Ordinary>},
        {"graph-free", Free, writer<Exit>, reader<Ordinary>},
        {"graph-chain", Chain, writer<Exit>, reader<Ordinary>},
        {"graph-fork", Fork, writer<Exit>, reader<Ordinary>},
        {"graph-join", Join, writer<Exit>, reader<Ordinary>},
        // S:28639–28652. The two columns below vary the release and
        // when the reader waits. tail follows all fences and triggers.
        {"trigger-before", PDL, writer<Trigger>, reader<Before>},
        {"trigger-after", PDL, writer<Trigger>, reader<After>},
        {"gpu-before", PDL, writer<Gpu>, reader<Before>},
        {"gpu-after", PDL, writer<Gpu>, reader<After>},
        {"trigger-omit", PDL, writer<Trigger>, reader<Omit>},
        {"gpu-omit", PDL, writer<Gpu>, reader<Omit>},
        {"sys-before", PDL, writer<Sys>, reader<Before>},
        {"cta-before", PDL, writer<Cta>, reader<Before>},
        {"repeat-gpu-before", PDL, writer<Again>, reader<Before>},
        {"cta0-exits-before", PDL, writer<Mixed>, reader<Before>},
        {"cta0-exits-after", PDL, writer<Mixed>, reader<After>},
        {"end-before", PDL, writer<Exit>, reader<Before>},
        {"end-after", PDL, writer<Exit>, reader<After>},
        {"early-chain-before", EarlyChain, writer<Trigger>, reader<Before>},
        {"early-chain-after", EarlyChain, writer<Trigger>, reader<After>},
        {"early-fork", EarlyFork, writer<Trigger>, reader<After>},
        {"graph-begun-before", Begun, writer<Exit>, reader<Before>},
        {"graph-begun-after", Begun, writer<Exit>, reader<After>},
        {"early-join-before", EarlyJoin, writer<Trigger>, reader<Before>},
        {"early-join-after", EarlyJoin, writer<Trigger>, reader<After>},
        {"mixed-join-before", MixedJoin, writer<Exit>, reader<Before>},
        {"mixed-join-after", MixedJoin, writer<Exit>, reader<After>},
        {"early-fork-gpu", EarlyFork, writer<Gpu>, reader<After>}
    };
    if (domains > 1) {
        rows.push_back({"remote-gpu-before", PDL, writer<Gpu>, reader<Before>, true});
        rows.push_back({"remote-sys-before", PDL, writer<Sys>, reader<Before>, true});
        rows.push_back({"remote-none-before", PDL, writer<Trigger>, reader<Before>, true});
        rows.push_back({"remote-none-after", PDL, writer<Trigger>, reader<After>, true});
    } else printf("SKIP remote single memory synchronization domain\n");

    const size_t bytes = (size * 2 + n * 3) * 128;
    U *p;
    Sample *out;
    CUDA(cudaMalloc(&p, bytes));
    CUDA(cudaMalloc(&out, size * 2 * sizeof(Sample)));
    std::vector<Sample> h(size * 2);
    std::vector<U> counts(n);
    U tag = 0;
    for (int k = 0; k < rounds; ++k) for (Row &r : rows) {
        const bool two = r.path == Chain || r.path == Fork || r.path == EarlyFork || r.path == EarlyChain;
        U *tail = p + size * 64;
        Args a{p, p + size * 32, tail + n * 64, tail,
               (two || r.path == Join || r.path == EarlyJoin || r.path == MixedJoin) ? tail + n * 32 : nullptr, out, ++tag, adds};
        CUDA(cudaMemsetAsync(p, 0, bytes, s));
        CUDA(cudaStreamSynchronize(s));
        if ((r.path >= Graph && r.path <= Join) || r.path >= EarlyFork) {
            graph(r, a, n, s);
        } else {
            launch(r.w, a, n, s);
            if (r.path == Query) {
                cudaError_t rc;
                while ((rc = cudaStreamQuery(s)) == cudaErrorNotReady) {}
                CUDA(rc);
            }
            if (r.path == Event) {
                CUDA(cudaEventRecord(e, s));
                CUDA(cudaStreamWaitEvent(t, e));
            }
            if (r.path == EarlyChain) launch(reader<After, true, true>, a, n, s, true);
            launch(r.r, a, n, r.path == Stream || r.path == PDL || r.path == EarlyChain ? s : t,
                   r.path == PDL || r.path == EarlyChain, r.remote);
        }
        CUDA(cudaDeviceSynchronize());
        const bool poll = r.r == reader<Poll>;
        const U wanted = poll ? lanes * adds : sum, length = poll ? n : 1;
        CUDA(cudaMemcpy(counts.data(), a.count, length * sizeof(U), cudaMemcpyDeviceToHost));
        for (U j = 0; j < length; ++j) if (counts[j] != wanted) {
            fprintf(stderr, "%s trial=%d final reductions[%u]=%u expected=%u\n", r.name, k, j, counts[j], wanted);
            return 1;
        }
        CUDA(cudaMemcpy(h.data(), out, size * (1 + two) * sizeof(Sample), cudaMemcpyDeviceToHost));
        for (U j = 0; j < size; ++j) {
            r.c.record(h[j], tag, wanted, poll, j < lanes);
            if (two) r.b.record(h[j + size], tag, sum, false, j < lanes);
        }
    }
    for (const Row &r : rows) {
        r.c.print(r.name, "C");
        if (r.b.checked || r.b.other) r.b.print(r.name, "B");
    }
    const bool polls = progress(s, p, rounds);
    CUDA(cudaFree(out));
    CUDA(cudaFree(p));
    CUDA(cudaEventDestroy(e));
    CUDA(cudaStreamDestroy(t));
    CUDA(cudaStreamDestroy(s));
    const Totals &control = rows.front().c;
    if (!polls || control.old != size * 1ull * rounds || control.oldStrong != control.old ||
        control.shortCount != control.old || control.beforeTail != control.old) {
        fprintf(stderr, "edges detector failed to read initial values before A\n");
        return 2;
    }
    for (const Row &r : rows) {
        if ((r.r == reader<Poll> && !r.c.checked) ||
            (r.w == writer<Premature> && !r.c.old)) {
            fprintf(stderr, "edges %s polling calibration silent\n", r.name);
            return 2;
        }
        if (r.w == writer<Trigger> && r.path == PDL && !r.remote && r.r == reader<Before> &&
            (!r.c.beforeTail || (!r.c.old && !r.c.oldStrong && !r.c.shortCount))) {
            fprintf(stderr, "edges trigger-before control silent, check overlap and SASS\n");
            return 2;
        }
    }
    return 0;
}
