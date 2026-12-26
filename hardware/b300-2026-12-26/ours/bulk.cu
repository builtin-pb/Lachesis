// When can another launch first see the last bulk write? S:23078-23100,
// 28635-28652. A single writer CTA, one resident CTA per SM. No reader
// in the independent wave has a stream dependency on the writer.
#include "common.cuh"
#include <algorithm>
#include <vector>

using U = unsigned;
using T = unsigned long long;
constexpr U lanes = 128, bytes = 128 * 1024, words = bytes / sizeof(U);
constexpr U ahead = 31, adds = 8192;
constexpr U armCycles = 4000000, pollCycles = 20000000;
enum End { Live, Issue, Commit, Read, Full, SignalCommit, SignalRead, Scalar, AfterRead };
enum View { Wave, Dependent, Stream };

struct Sample {
    T start;
    U seen, old, changed, other, timeout, afterWait;
};
struct State {
    alignas(256) U owner, armed, expired, missed;
    alignas(256) U slots;
    alignas(256) U issued;
    alignas(256) U lastSm;
    T last;
    alignas(128) Sample overlap, probe;
};

__device__ __forceinline__ U sm() {
    U id;
    asm volatile("mov.u32 %0, %%smid;" : "=r"(id));
    return id + 1;  // zero is unclaimed
}
__device__ __forceinline__ U load(const U *p) {
    U v;
    asm volatile("ld.relaxed.sys.global.u32 %0, [%1];" : "=r"(v) : "l"(p) : "memory");
    return v;
}
__device__ __forceinline__ void mark(U *p, U v) {
    asm volatile("st.relaxed.gpu.global.u32 [%0], %1;" :: "l"(p), "r"(v) : "memory");
}
__device__ __forceinline__ bool await(const U *p, U n, U limit) {
    T t = clock64();
    while (load(p) < n) {
        if (clock64() - t >= limit) return false;
        __nanosleep(128);
    }
    return true;
}

template<End end, bool reduce>
__global__ void writeTail(State *s, U *queue, U *dst, U tag, U partners) {
    extern __shared__ __align__(128) U src[];
    if constexpr (end != Scalar) {
        for (U i = threadIdx.x; i < words; i += lanes) src[i] = tag;
        asm volatile("fence.proxy.async.shared::cta;" ::: "memory");
    }
    if (!threadIdx.x && partners) {
        mark(&s->owner, sm());
        if (!await(&s->armed, partners, armCycles)) s->missed = 1;
    }
    __syncthreads();
    if constexpr (end == Scalar) {
        // Timing control for a post-retirement observation (T396, T893).
        #pragma unroll 1
        for (U j = 1; j < adds; ++j)
            asm volatile("red.relaxed.gpu.global.add.u32 [%0], 1;" :: "l"(dst) : "memory");
        if (!threadIdx.x) {
            s->lastSm = sm();
            s->last = clock64();
        }
        asm volatile("red.relaxed.gpu.global.add.u32 [%0], 1;" :: "l"(dst) : "memory");
    } else {
        if (threadIdx.x) return;
        U srcAddr = __cvta_generic_to_shared(src);
        #pragma unroll
        for (U j = 0; j < ahead; ++j)
            asm volatile("cp.async.bulk.global.shared::cta.bulk_group [%0], [%1], %2;"
                         :: "l"(queue + words*j), "r"(srcAddr), "n"(bytes) : "memory");

        // A timing reference only. The slot, never this clock, witnesses exit.
        s->lastSm = sm();
        s->last = clock64();
        if constexpr (reduce)
            asm volatile("cp.reduce.async.bulk.global.shared::cta.bulk_group.add.u32 [%0], [%1], %2;"
                         :: "l"(dst), "r"(srcAddr), "n"(bytes) : "memory");
        else
            asm volatile("cp.async.bulk.global.shared::cta.bulk_group [%0], [%1], %2;"
                         :: "l"(dst), "r"(srcAddr), "n"(bytes) : "memory");

        // Paired live controls mark issue or return from the read wait.
        if constexpr (end != Issue) asm volatile("cp.async.bulk.commit_group;" ::: "memory");
        if constexpr (end == Read || end == SignalRead || end == AfterRead)
            asm volatile("cp.async.bulk.wait_group.read 0;" ::: "memory");
        if constexpr (end == Live || end == AfterRead) {
            // With an independent store alone, ptxas 13.3 hoists it above
            // DEPBAR. Use the same single-lane warp barrier in both arms.
            asm volatile("bar.warp.sync 1;" ::: "memory");
            mark(&s->issued, 1);
        }
        if constexpr (end == SignalCommit || end == SignalRead)
            asm volatile("fence.release.gpu; griddepcontrol.launch_dependents;" ::: "memory");
        if constexpr (end == Full || end == Live || end == AfterRead || end == SignalCommit || end == SignalRead)
            asm volatile("cp.async.bulk.wait_group 0;" ::: "memory");
    }
}

// One warp samples the last word of each 4 KiB page. Count a transition
// only if the SAME lane reloaded the SAME location and saw the exact tag.
template<View view>
__global__ void observe(State *s, U *dst, U tag, bool scalar, bool live) {
    const U lane = threadIdx.x;
    const U *p = scalar ? dst : dst + (lane + 1) * (words / 32) - 1;
    // Get the earliest sample on the freed SM, before fetching metadata.
    // If this is another SM, discard that sample and take a new one below.
    U entered = view == Wave ? sm() : 0;
    T begin = clock64();
    U first = load(p);
    bool slot = false;
    if constexpr (view == Wave) {
        // Each CTA reserves > half an SM. Identifying the writer's SM
        // from inside this CTA excludes both co-residency and starting
        // before the writer. Other CTAs hold their slots until it starts.
        U owner = 0;
        if (!lane && await(&s->owner, 1, pollCycles)) owner = load(&s->owner);
        owner = __shfl_sync(~0u, owner, 0);
        if (!owner || __any_sync(~0u, sm() != entered)) return;
        slot = entered == owner;
        if (!slot) {
            U ticket = 0;
            if (!lane) ticket = atomicAdd(&s->armed, 1u);
            ticket = __shfl_sync(~0u, ticket, 0);
            if (ticket) {
                if (!lane && !await(&s->slots, 1, pollCycles)) atomicAdd(&s->expired, 1u);
                return;
            }
            // Ticket zero stays resident to see the transfer in progress.
            // In the marked arms, re-read only after observing the mark.
            if (live) {
                U issued = 0;
                if (!lane) issued = await(&s->issued, 1, pollCycles);
                if (!__shfl_sync(~0u, issued, 0)) return;
            }
            begin = clock64();
            first = load(p);
        }
    }

    U v = first;
    if constexpr (view == Dependent) {
        asm volatile("griddepcontrol.wait;" ::: "memory");
        v = load(p);
    }
    bool old = scalar ? first < tag : first == 0;
    bool bad = (!old && first != tag);
    bool shortAfter = view == Dependent && (scalar ? v < tag : v == 0);
    while (v != tag && clock64() - begin < pollCycles) {
        if (scalar ? v > tag : v != 0) { bad = true; break; }
        v = load(p);
    }
    constexpr U all = ~0u;
    U o = __ballot_sync(all, old), c = __ballot_sync(all, old && v == tag);
    U b = __ballot_sync(all, bad), t = __ballot_sync(all, !bad && v != tag);
    U w = __ballot_sync(all, shortAfter);
    if (!lane) {
        if (slot && atomicAdd(&s->slots, 1u)) return;
        Sample *r = view == Wave && !slot ? &s->overlap : &s->probe;
        *r = {begin, 1, o, c, b, t, w};
        if constexpr (view == Wave)
            if (!slot && !await(&s->slots, 1, pollCycles)) atomicAdd(&s->expired, 1u);
    }
}

struct Counts {
    U trials = 0, old = 0, changed = 0, hits = 0, bad = 0, timeout = 0, after = 0;
    void add(Sample r) {
        ++trials;
        old += __builtin_popcount(r.old);
        changed += __builtin_popcount(r.changed);
        hits += !!r.changed;
        bad += __builtin_popcount(r.other);
        timeout += __builtin_popcount(r.timeout);
        after += __builtin_popcount(r.afterWait);
    }
    void print(const char *name) const {
        printf(" %s trials=%u old=%u old_to_tag=%u hit_trials=%u other=%u timeout=%u after_wait_old=%u",
               name, trials, old, changed, hits, bad, timeout, after);
    }
};

template<class Kernel>
void oneSlot(Kernel kernel, U threads) {
    CUDA(cudaFuncSetAttribute(kernel, cudaFuncAttributeMaxDynamicSharedMemorySize, bytes));
    int maxBlocks;
    CUDA(cudaOccupancyMaxActiveBlocksPerMultiprocessor(&maxBlocks, kernel, threads, bytes));
    if (maxBlocks != 1) {
        fprintf(stderr, "need one resident CTA per SM, got %d\n", maxBlocks);
        std::exit(1);
    }
}

struct Run {
    U rounds, sms;
    cudaStream_t a, b;
    State *state;
    U *queue, *dst, *host, *mapped;
    std::vector<U> buf;
    U nextTag = 0x51000000u;
    bool calibrated = true;

    template<End end, bool reduce>
    void row(const char *label, View view, bool slow) {
        constexpr bool scalar = end == Scalar, marked = end == Live || end == AfterRead;
        auto writer = writeTail<end, reduce>;
        oneSlot(writer, lanes);
        cudaLaunchAttribute attr{};
        attr.id = cudaLaunchAttributeProgrammaticStreamSerialization;
        attr.val.programmaticStreamSerializationAllowed = 1;
        cudaLaunchConfig_t cfg{};
        cfg.gridDim = dim3(1);
        cfg.blockDim = dim3(32);
        cfg.stream = a;
        cfg.attrs = &attr;
        cfg.numAttrs = 1;

        Counts overlap, sample;
        U armFail = 0, slotFail = 0, missing = 0, lateHold = 0, badEnd = 0;
        U paired = 0;
        T minGap = ~T(0), sumGap = 0;
        const bool hostTail = slow && !reduce;
        U *target = hostTail ? mapped + ahead * words : dst;
        U *final = hostTail ? host + ahead * words : buf.data();
        for (U k = 0; k < rounds; ++k) {
            U tag = scalar ? lanes * adds : ++nextTag;
            if (hostTail) std::fill_n(final, words, 0u);
            else CUDA(cudaMemsetAsync(dst, 0, bytes, a));
            CUDA(cudaMemsetAsync(state, 0, sizeof(State), a));
            CUDA(cudaStreamSynchronize(a));

            writer<<<1,lanes,bytes,a>>>(state, slow ? mapped : queue, target, tag,
                                        view == Wave ? sms - 1 : 0);
            CUDA(cudaGetLastError());
            if (view == Wave)
                observe<Wave><<<sms,32,bytes,b>>>(state, target, tag, scalar, marked);
            else if (view == Dependent)
                CUDA(cudaLaunchKernelEx(&cfg, observe<Dependent>, state, target, tag, scalar, false));
            else
                observe<Stream><<<1,32,0,a>>>(state, target, tag, scalar, false);
            CUDA(cudaGetLastError());
            CUDA(cudaStreamSynchronize(a));
            CUDA(cudaStreamSynchronize(b));

            State r;
            CUDA(cudaMemcpy(&r, state, sizeof r, cudaMemcpyDeviceToHost));
            if (!hostTail) CUDA(cudaMemcpy(final, target, bytes, cudaMemcpyDeviceToHost));
            if (!std::all_of(final, final + (scalar ? 1 : words), [=](U v){ return v == tag; })) {
                ++badEnd;
                continue;
            }
            bool absent = !r.probe.seen || (view == Wave && !r.overlap.seen);
            missing += absent;
            if (view == Wave) {
                bool badSlot = r.slots != 1 || r.armed != sms - 1 ||
                               !r.last || r.probe.start < r.last || r.owner != r.lastSm;
                slotFail += badSlot;
                armFail += r.missed;
                lateHold += !!r.expired;
                if (r.missed || r.expired || badSlot || absent) continue;
                T gap = r.probe.start - r.last;
                minGap = std::min(minGap, gap);
                sumGap += gap;
                overlap.add(r.overlap);
                paired += !!(r.overlap.changed & r.probe.changed);
            }
            if (!absent) sample.add(r.probe);
        }
        printf("bulk path=%s end=%s arm_fail=%u slot_fail=%u hold_fail=%u missing=%u final_bad_trials=%u",
               scalar ? "scalar" : reduce ? (slow ? "host-queue-device-add" : "device-add") :
               (slow ? "host-copy" : "device-copy"), label, armFail, slotFail, lateHold, missing, badEnd);
        if (view == Wave) {
            printf(" paired_trials=%u gap_min=%llu gap_mean=%llu", paired, sample.trials ? minGap : 0,
                   sample.trials ? sumGap / sample.trials : 0);
            overlap.print(end == Live ? "post_issue" : end == AfterRead ? "post_read" : "concurrent");
        }
        sample.print(view == Wave ? "slot" : view == Stream ? "stream" : "pdl");
        puts("");
        calibrated &= sample.trials && !badEnd && !sample.bad && !sample.timeout &&
                      !overlap.bad && !overlap.timeout;
        if (end == Live) calibrated &= overlap.hits != 0;
        if (scalar && view != Stream && !sample.hits)
            puts("UNCALIBRATED no post-exit short scalar count for this observer");
    }

    template<bool reduce>
    void series(bool slow) {
        row<Live, reduce>("live", Wave, slow);
        row<AfterRead, reduce>("after-read", Wave, slow);
        for (View view : {Wave, Dependent, Stream}) {
            row<Issue, reduce>("issue", view, slow);
            row<Commit, reduce>("commit", view, slow);
            row<Read, reduce>("read", view, slow);
            row<Full, reduce>("full", view, slow);
        }
        row<SignalCommit, reduce>("commit-trigger", Dependent, slow);
        row<SignalRead, reduce>("read-trigger", Dependent, slow);
    }
};

int main(int argc, char **argv) {
    setvbuf(stdout, nullptr, _IOLBF, 0);
    cudaDeviceProp p;
    CUDA(cudaGetDeviceProperties(&p, 0));
    Run r{};
    r.rounds = argc > 1 ? atoi(argv[1]) : 128;
    r.sms = p.multiProcessorCount;
    printf("bulk device=%s sms=%u shared_per_sm=%zu reserve=%u rounds=%u queue=%ux%u tail=%u lanes_sampled=32\n",
           p.name, r.sms, p.sharedMemPerMultiprocessor, bytes, r.rounds, ahead, bytes, bytes);
    if (p.sharedMemPerMultiprocessor >= 2 * bytes || r.sms < 2 || !p.concurrentKernels) {
        fputs("need concurrent kernels, at least two SMs and exclusive SM slots\n", stderr);
        return 1;
    }
    oneSlot(observe<Wave>, 32);
    CUDA(cudaStreamCreateWithFlags(&r.a, cudaStreamNonBlocking));
    CUDA(cudaStreamCreateWithFlags(&r.b, cudaStreamNonBlocking));
    CUDA(cudaMalloc(&r.state, sizeof(State)));
    CUDA(cudaMalloc(&r.queue, ahead * bytes));
    CUDA(cudaMalloc(&r.dst, bytes));
    r.buf.resize(words);
    for (View view : {Wave, Dependent, Stream}) r.row<Scalar, false>("red", view, false);
    r.series<false>(false);
    r.series<true>(false);
    if (p.canMapHostMemory) {
        CUDA(cudaHostAlloc(&r.host, (ahead + 1) * bytes, cudaHostAllocMapped));
        CUDA(cudaHostGetDevicePointer(&r.mapped, r.host, 0));
        r.series<false>(true);
        r.series<true>(true);  // queue on host, atomic destination always local
        CUDA(cudaFreeHost(r.host));
    } else puts("SKIP mapped host memory unavailable");
    CUDA(cudaFree(r.dst));
    CUDA(cudaFree(r.queue));
    CUDA(cudaFree(r.state));
    CUDA(cudaStreamDestroy(r.b));
    CUDA(cudaStreamDestroy(r.a));
    return r.calibrated ? 0 : 2;
}
