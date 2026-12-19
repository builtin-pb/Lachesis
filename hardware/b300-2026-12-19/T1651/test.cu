// T1651: tmem-release (T1508's harness, TRIHWFENCE1) with PTX's canonical tcgen05 hand-off over RELAXED
// synchronization (S:41254-41265, S:41343-41395): REL 5 (`mbar`) is mbarrier.arrive.relaxed.cluster.shared::cta by
// every producer lane on a hand-off barrier of count 32, the consumer looping on
// mbarrier.try_wait.parity.relaxed.cluster (phase t of trial t); REL 6 (`rlx`) is st.relaxed.cta.shared of the
// lane's own flag word, the consumer spinning on ld.relaxed.cta.shared of it. AF 0 drops the consumer's
// tcgen05.fence::after_thread_sync. Flags are per lane (s_flag[lane]) for every shared release. Only `st` kernels are
// built for REL 5 and 6, and AF 0 only at Q and F.
//
// tmem-release (TRIHWFENCE1): does a finished Tensor Memory access stay ahead of a release store when
// tcgen05.fence::before_thread_sync is left out (S:41343-41361)?
//
// Warps 0 (producer) and 4 (consumer) of one CTA share Tensor Memory lanes 0-31 (S:41014-41016). Per trial t:
//   both:     tcgen05.fence::before_thread_sync; bar.sync 1, 64; tcgen05.fence::after_thread_sync   (rendezvous)
//   producer: spin d in [0, D0); [MMAs]; t0; [queue: QN x16 accesses, then SQ x32 stores, to other columns];
//             the measured access of the cell (W columns); the row's wait; [fence]; the row's release of the flag
//             (value base + t + 1); t1 right after the release; then tcgen05.fence::before_thread_sync and td. In SASS
//             that fence waits only on the measured access's scoreboard, not on the queue's or the MMAs', so td is
//             when the producer's warp saw its measured access report completion. The queue's stores take their
//             sources from 32 registers loaded once and kept live, so the measured access never waits for a queued
//             store to read its registers (ptxas would otherwise reuse them and wait)
//   consumer: acquire loop on the flag (bounded); tcgen05.fence::after_thread_sync; tc; the other access of the cell
//             (with W 64 or 128, of its last 16 columns only, which the producer's access reaches last)
// ACC 0 (`ld` row): producer tcgen05.ld; consumer tcgen05.st of the new value. Wrong: the producer read the new value.
// ACC 1 (`st` row): producer tcgen05.st of the new value; consumer tcgen05.ld. Wrong: the consumer read the old value.
// POS (where the release sits):  Q  access; wait; release                  (question, no fence)
//                                F  access; wait; before-fence; release    (PTX's pattern)
//                                C1 access; release; wait                  (release above the wait; in the ld rows
//                                                                          the same machine code as Q, see README)
//                                C2 queue; release; access; wait           (detector: release above the access)
//                                C3 release; queue; access; wait           (detector: release above queue and access)
//                                CD queue; release; spin dr; access; wait  (detector: how late an access must be)
// REL (the release):  0 st.release.cta.shared   1 fence.acq_rel.cta; st.relaxed.cta.shared
//                     2 atom.release.cta.shared.exch   3 st.release.cluster.shared   4 st.release.gpu.global
// Consumers wait with ld.acquire.cta.shared (REL 0-3) or ld.acquire.gpu.global (REL 4).
// Pending probe: per trial, gap = tc - td on the SM's clock: the consumer's access issued gap cycles after the
// producer's access reported completion; a negative gap means the consumer's access issued while the producer's was
// still pending in the scoreboard sense. The kernel bins every trial, and every wrong trial, by gap. td comes late
// (write-back, rescheduling) and tc early (the consumer's access has yet to reach Tensor Memory), so small negative
// gaps occur without any window: the gaps of the detectors' wrong trials show where an access is really overtaken.
// Width W is compile-time: 1, 16 (QN 0 or 4; not with st.release.gpu, which ptxas always waits), 64 or 128 (QN 0, no
// store queue; st.release.cta only; 128: two-CTA geometry, no MMAs). Levers at run time: geometry (1 CTA/SM x 16
// warps with 512 columns, or 2 CTAs/SM x 8 warps with 256 each), queue columns near or far, x32 store queue depth,
// MMAs per trial (N 256, or N 64 with 256 columns), flood warps on Tensor Memory, the producer's pre-access spin,
// CD's post-release spin.
// Nothing hangs on purpose: every wait is bounded and counted, and the host stops a launch after 20 s.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <chrono>
#include <unistd.h>
#include <cuda_runtime.h>

#define DEV __device__ __forceinline__

enum { ACC_LD = 0, ACC_ST = 1 };
enum { REL_CTA = 0, REL_FENCE = 1, REL_ATOM = 2, REL_CLUSTER = 3, REL_GPU = 4, REL_MBAR = 5, REL_RLX = 6, NREL = 7 };
enum { POS_Q = 0, POS_F = 1, POS_C1 = 2, POS_C2 = 3, POS_C3 = 4, POS_CD = 5, NPOS = 6 };
#define NBIN 13
// gap bins (cycles), split at -1024, -512, -256, -128, -64, -32, -16, 0, 16, 64, 256, 1024: bin b holds the gaps at or
// above the first b of these edges, so bins 0-7 are negative gaps
enum { CNT_TRIALS, CNT_WORDS, CNT_WRONG, CNT_GARBAGE, CNT_TMO, CNT_POLLS, CNT_FLOODIT, CNT_RESIDENT, CNT_MMATMO,
       CNT_SINK, CNT_DT1, CNT_DTD, CNT_WTRIALS, CNT_BIN, CNT_WBIN = CNT_BIN + NBIN, CNT_N = CNT_WBIN + NBIN };

static const char* ACC_NAME[2] = {"ld", "st"};
static const char* POS_NAME[NPOS] = {"Q", "F", "C1", "C2", "C3", "CD"};
static const char* REL_KEY[NREL] = {"cta", "acqrel", "atom", "cluster", "gpu", "mbar", "rlx"};

#define POLL_MAX (1 << 16)
#define FLOOD_CAP (1u << 22)
#define TMAX 2048
// Tensor Memory columns (lanes 0-31 for warps 0, 4, 8, 12): the cell 0-15 (0-63 or 0-127 with W 64 or 128), near
// queue 16-79, x32 store queue and far queue 192-255, flood 160-191; MMA D at 96-159 (N 64, 256 columns) or 256-511
// (N 256, 512 columns).
#define COL_CELL 0
#define COL_NEAR 16
#define COL_FLOOD 160
#define COL_FAR 192
// Dynamic shared memory: MMA A at 0 (16 KiB), B at 16 KiB (8 or 32 KiB), per-trial records at 48 KiB.
#define SM_REC (48 * 1024)

struct Params {
  unsigned long long* cnt;
  unsigned* gflag;    // per-CTA global flag, 64 words apart
  unsigned* smcount;  // per-SM resident CTAs
  int trials;         // <= TMAX
  int qfar;           // QN queue at columns 192-255 instead of 16-79
  int sq;             // x32 stores to columns 192-255 after the QN queue (ld rows: only with QN 0; not with W 64)
  int mma;            // MMAs per trial (warp 0, lane 0)
  int flood;          // 0 none; 1 warps 8, 12 load; 2 warps 8, 12 store; 3 every warp but 0 and 4 loads its quarter
  unsigned d0;        // producer's pre-access spin drawn from [0, d0); a power of two, or 0
  unsigned dr;        // CD: spin between the release and the access
  unsigned base;      // flag values of this launch: base + t + 1
  unsigned ncols;     // Tensor Memory columns per CTA: 512 (one CTA per SM) or 256
};

DEV void ld1(uint32_t a, uint32_t (&r)[1]) {
  asm volatile("tcgen05.ld.sync.aligned.32x32b.x1.b32 {%0}, [%1];" : "=r"(r[0]) : "r"(a) : "memory");
}
DEV void ld16(uint32_t a, uint32_t (&r)[16]) {
  asm volatile("tcgen05.ld.sync.aligned.32x32b.x16.b32 {%0,%1,%2,%3,%4,%5,%6,%7,%8,%9,%10,%11,%12,%13,%14,%15}, [%16];"
               : "=r"(r[0]), "=r"(r[1]), "=r"(r[2]), "=r"(r[3]), "=r"(r[4]), "=r"(r[5]), "=r"(r[6]), "=r"(r[7]),
                 "=r"(r[8]), "=r"(r[9]), "=r"(r[10]), "=r"(r[11]), "=r"(r[12]), "=r"(r[13]), "=r"(r[14]), "=r"(r[15])
               : "r"(a) : "memory");
}
DEV void ld32(uint32_t a, uint32_t (&r)[32]) {
  asm volatile("tcgen05.ld.sync.aligned.32x32b.x32.b32 {%0,%1,%2,%3,%4,%5,%6,%7,%8,%9,%10,%11,%12,%13,%14,%15,%16,%17,"
               "%18,%19,%20,%21,%22,%23,%24,%25,%26,%27,%28,%29,%30,%31}, [%32];"
               : "=r"(r[0]), "=r"(r[1]), "=r"(r[2]), "=r"(r[3]), "=r"(r[4]), "=r"(r[5]), "=r"(r[6]), "=r"(r[7]),
                 "=r"(r[8]), "=r"(r[9]), "=r"(r[10]), "=r"(r[11]), "=r"(r[12]), "=r"(r[13]), "=r"(r[14]), "=r"(r[15]),
                 "=r"(r[16]), "=r"(r[17]), "=r"(r[18]), "=r"(r[19]), "=r"(r[20]), "=r"(r[21]), "=r"(r[22]), "=r"(r[23]),
                 "=r"(r[24]), "=r"(r[25]), "=r"(r[26]), "=r"(r[27]), "=r"(r[28]), "=r"(r[29]), "=r"(r[30]), "=r"(r[31])
               : "r"(a) : "memory");
}
DEV void ld64(uint32_t a, uint32_t (&r)[64]) {
  asm volatile("tcgen05.ld.sync.aligned.32x32b.x64.b32 {%0,%1,%2,%3,%4,%5,%6,%7,%8,%9,%10,%11,%12,%13,%14,%15,"
               "%16,%17,%18,%19,%20,%21,%22,%23,%24,%25,%26,%27,%28,%29,%30,%31,"
               "%32,%33,%34,%35,%36,%37,%38,%39,%40,%41,%42,%43,%44,%45,%46,%47,"
               "%48,%49,%50,%51,%52,%53,%54,%55,%56,%57,%58,%59,%60,%61,%62,%63}, [%64];"
               : "=r"(r[0]), "=r"(r[1]), "=r"(r[2]), "=r"(r[3]), "=r"(r[4]), "=r"(r[5]), "=r"(r[6]), "=r"(r[7]),
                 "=r"(r[8]), "=r"(r[9]), "=r"(r[10]), "=r"(r[11]), "=r"(r[12]), "=r"(r[13]), "=r"(r[14]), "=r"(r[15]),
                 "=r"(r[16]), "=r"(r[17]), "=r"(r[18]), "=r"(r[19]), "=r"(r[20]), "=r"(r[21]), "=r"(r[22]), "=r"(r[23]),
                 "=r"(r[24]), "=r"(r[25]), "=r"(r[26]), "=r"(r[27]), "=r"(r[28]), "=r"(r[29]), "=r"(r[30]), "=r"(r[31]),
                 "=r"(r[32]), "=r"(r[33]), "=r"(r[34]), "=r"(r[35]), "=r"(r[36]), "=r"(r[37]), "=r"(r[38]), "=r"(r[39]),
                 "=r"(r[40]), "=r"(r[41]), "=r"(r[42]), "=r"(r[43]), "=r"(r[44]), "=r"(r[45]), "=r"(r[46]), "=r"(r[47]),
                 "=r"(r[48]), "=r"(r[49]), "=r"(r[50]), "=r"(r[51]), "=r"(r[52]), "=r"(r[53]), "=r"(r[54]), "=r"(r[55]),
                 "=r"(r[56]), "=r"(r[57]), "=r"(r[58]), "=r"(r[59]), "=r"(r[60]), "=r"(r[61]), "=r"(r[62]), "=r"(r[63])
               : "r"(a) : "memory");
}
DEV void ld128(uint32_t a, uint32_t (&r)[128]) {
  asm volatile("tcgen05.ld.sync.aligned.32x32b.x128.b32 {%0,%1,%2,%3,%4,%5,%6,%7,%8,%9,%10,%11,%12,%13,%14,%15,"
               "%16,%17,%18,%19,%20,%21,%22,%23,%24,%25,%26,%27,%28,%29,%30,%31,"
               "%32,%33,%34,%35,%36,%37,%38,%39,%40,%41,%42,%43,%44,%45,%46,%47,"
               "%48,%49,%50,%51,%52,%53,%54,%55,%56,%57,%58,%59,%60,%61,%62,%63,"
               "%64,%65,%66,%67,%68,%69,%70,%71,%72,%73,%74,%75,%76,%77,%78,%79,"
               "%80,%81,%82,%83,%84,%85,%86,%87,%88,%89,%90,%91,%92,%93,%94,%95,"
               "%96,%97,%98,%99,%100,%101,%102,%103,%104,%105,%106,%107,%108,%109,%110,%111,"
               "%112,%113,%114,%115,%116,%117,%118,%119,%120,%121,%122,%123,%124,%125,%126,%127}, [%128];"
               : "=r"(r[0]), "=r"(r[1]), "=r"(r[2]), "=r"(r[3]), "=r"(r[4]), "=r"(r[5]), "=r"(r[6]), "=r"(r[7]),
                 "=r"(r[8]), "=r"(r[9]), "=r"(r[10]), "=r"(r[11]), "=r"(r[12]), "=r"(r[13]), "=r"(r[14]), "=r"(r[15]),
                 "=r"(r[16]), "=r"(r[17]), "=r"(r[18]), "=r"(r[19]), "=r"(r[20]), "=r"(r[21]), "=r"(r[22]), "=r"(r[23]),
                 "=r"(r[24]), "=r"(r[25]), "=r"(r[26]), "=r"(r[27]), "=r"(r[28]), "=r"(r[29]), "=r"(r[30]), "=r"(r[31]),
                 "=r"(r[32]), "=r"(r[33]), "=r"(r[34]), "=r"(r[35]), "=r"(r[36]), "=r"(r[37]), "=r"(r[38]), "=r"(r[39]),
                 "=r"(r[40]), "=r"(r[41]), "=r"(r[42]), "=r"(r[43]), "=r"(r[44]), "=r"(r[45]), "=r"(r[46]), "=r"(r[47]),
                 "=r"(r[48]), "=r"(r[49]), "=r"(r[50]), "=r"(r[51]), "=r"(r[52]), "=r"(r[53]), "=r"(r[54]), "=r"(r[55]),
                 "=r"(r[56]), "=r"(r[57]), "=r"(r[58]), "=r"(r[59]), "=r"(r[60]), "=r"(r[61]), "=r"(r[62]), "=r"(r[63]),
                 "=r"(r[64]), "=r"(r[65]), "=r"(r[66]), "=r"(r[67]), "=r"(r[68]), "=r"(r[69]), "=r"(r[70]), "=r"(r[71]),
                 "=r"(r[72]), "=r"(r[73]), "=r"(r[74]), "=r"(r[75]), "=r"(r[76]), "=r"(r[77]), "=r"(r[78]), "=r"(r[79]),
                 "=r"(r[80]), "=r"(r[81]), "=r"(r[82]), "=r"(r[83]), "=r"(r[84]), "=r"(r[85]), "=r"(r[86]), "=r"(r[87]),
                 "=r"(r[88]), "=r"(r[89]), "=r"(r[90]), "=r"(r[91]), "=r"(r[92]), "=r"(r[93]), "=r"(r[94]), "=r"(r[95]),
                 "=r"(r[96]), "=r"(r[97]), "=r"(r[98]), "=r"(r[99]), "=r"(r[100]), "=r"(r[101]), "=r"(r[102]), "=r"(r[103]),
                 "=r"(r[104]), "=r"(r[105]), "=r"(r[106]), "=r"(r[107]), "=r"(r[108]), "=r"(r[109]), "=r"(r[110]), "=r"(r[111]),
                 "=r"(r[112]), "=r"(r[113]), "=r"(r[114]), "=r"(r[115]), "=r"(r[116]), "=r"(r[117]), "=r"(r[118]), "=r"(r[119]),
                 "=r"(r[120]), "=r"(r[121]), "=r"(r[122]), "=r"(r[123]), "=r"(r[124]), "=r"(r[125]), "=r"(r[126]), "=r"(r[127])
               : "r"(a) : "memory");
}
DEV void st1(uint32_t a, uint32_t v) {
  asm volatile("tcgen05.st.sync.aligned.32x32b.x1.b32 [%0], {%1};" ::"r"(a), "r"(v) : "memory");
}
DEV void st16(uint32_t a, uint32_t v) {
  asm volatile("tcgen05.st.sync.aligned.32x32b.x16.b32 [%0], {%1,%1,%1,%1,%1,%1,%1,%1,%1,%1,%1,%1,%1,%1,%1,%1};" ::"r"(a),
               "r"(v) : "memory");
}
#define V8 "%1,%1,%1,%1,%1,%1,%1,%1"
DEV void st64(uint32_t a, uint32_t v) {  // one register repeated: ptxas copies it into one 64-register block
  asm volatile("tcgen05.st.sync.aligned.32x32b.x64.b32 [%0], {" V8 "," V8 "," V8 "," V8 "," V8 "," V8 "," V8 "," V8
               "};" ::"r"(a), "r"(v)
               : "memory");
}
DEV void st128(uint32_t a, uint32_t v) {  // one register repeated: ptxas copies it into one 128-register block
  asm volatile("tcgen05.st.sync.aligned.32x32b.x128.b32 [%0], {" V8 "," V8 "," V8 "," V8 "," V8 "," V8 "," V8 "," V8
               "," V8 "," V8 "," V8 "," V8 "," V8 "," V8 "," V8 "," V8 "};" ::"r"(a), "r"(v)
               : "memory");
}
// The queue's stores: 16 or 32 distinct source registers.
DEV void st16v(uint32_t a, const uint32_t (&s)[32]) {
  asm volatile("tcgen05.st.sync.aligned.32x32b.x16.b32 [%0], {%1,%2,%3,%4,%5,%6,%7,%8,%9,%10,%11,%12,%13,%14,%15,%16};"
               ::"r"(a), "r"(s[0]), "r"(s[1]), "r"(s[2]), "r"(s[3]), "r"(s[4]), "r"(s[5]), "r"(s[6]), "r"(s[7]),
               "r"(s[8]), "r"(s[9]), "r"(s[10]), "r"(s[11]), "r"(s[12]), "r"(s[13]), "r"(s[14]), "r"(s[15])
               : "memory");
}
DEV void st32v(uint32_t a, const uint32_t (&s)[32]) {
  asm volatile("tcgen05.st.sync.aligned.32x32b.x32.b32 [%0], {%1,%2,%3,%4,%5,%6,%7,%8,%9,%10,%11,%12,%13,%14,%15,%16,"
               "%17,%18,%19,%20,%21,%22,%23,%24,%25,%26,%27,%28,%29,%30,%31,%32};"
               ::"r"(a), "r"(s[0]), "r"(s[1]), "r"(s[2]), "r"(s[3]), "r"(s[4]), "r"(s[5]), "r"(s[6]), "r"(s[7]),
               "r"(s[8]), "r"(s[9]), "r"(s[10]), "r"(s[11]), "r"(s[12]), "r"(s[13]), "r"(s[14]), "r"(s[15]),
               "r"(s[16]), "r"(s[17]), "r"(s[18]), "r"(s[19]), "r"(s[20]), "r"(s[21]), "r"(s[22]), "r"(s[23]),
               "r"(s[24]), "r"(s[25]), "r"(s[26]), "r"(s[27]), "r"(s[28]), "r"(s[29]), "r"(s[30]), "r"(s[31])
               : "memory");
}
template <int W> DEV void ldw(uint32_t a, uint32_t (&r)[W]) {
  if constexpr (W == 1) ld1(a, r); else if constexpr (W == 16) ld16(a, r); else if constexpr (W == 64) ld64(a, r);
  else ld128(a, r);
}
template <int W> DEV void stw(uint32_t a, uint32_t v) {
  if constexpr (W == 1) st1(a, v); else if constexpr (W == 16) st16(a, v); else if constexpr (W == 64) st64(a, v);
  else st128(a, v);
}
DEV void wait_ld() { asm volatile("tcgen05.wait::ld.sync.aligned;" ::: "memory"); }
DEV void wait_st() { asm volatile("tcgen05.wait::st.sync.aligned;" ::: "memory"); }
DEV void before() { asm volatile("tcgen05.fence::before_thread_sync;" ::: "memory"); }
DEV void after() { asm volatile("tcgen05.fence::after_thread_sync;" ::: "memory"); }
DEV void bar1() { asm volatile("bar.sync 1, 64;" ::: "memory"); }
DEV uint32_t clk() {  // low word of %clock64 (CS2R; %clock's S2UR is slow under load)
  unsigned long long c;
  asm volatile("mov.u64 %0, %%clock64;" : "=l"(c)::"memory");
  return (uint32_t)c;
}

template <int REL> DEV void release(uint32_t fs, uint64_t fg, uint32_t hb, uint32_t v) {
  if constexpr (REL == REL_MBAR)
    asm volatile("{\n\t.reg .b64 s;\n\tmbarrier.arrive.relaxed.cluster.shared::cta.b64 s, [%0];\n\t}" ::"r"(hb)
                 : "memory");
  else if constexpr (REL == REL_RLX)
    asm volatile("st.relaxed.cta.shared::cta.u32 [%0], %1;" ::"r"(fs), "r"(v) : "memory");
  else if constexpr (REL == REL_CTA)
    asm volatile("st.release.cta.shared::cta.u32 [%0], %1;" ::"r"(fs), "r"(v) : "memory");
  else if constexpr (REL == REL_FENCE)
    asm volatile("fence.acq_rel.cta;\n\tst.relaxed.cta.shared::cta.u32 [%0], %1;" ::"r"(fs), "r"(v) : "memory");
  else if constexpr (REL == REL_ATOM)
    asm volatile("{\n\t.reg .b32 o;\n\tatom.release.cta.shared::cta.exch.b32 o, [%0], %1;\n\t}" ::"r"(fs), "r"(v)
                 : "memory");
  else if constexpr (REL == REL_CLUSTER)
    asm volatile("st.release.cluster.shared::cta.u32 [%0], %1;" ::"r"(fs), "r"(v) : "memory");
  else
    asm volatile("st.release.gpu.global.u32 [%0], %1;" ::"l"(fg), "r"(v) : "memory");
}
template <int REL> DEV uint32_t acquire(uint32_t fs, uint64_t fg) {
  uint32_t v;
  if constexpr (REL == REL_GPU)
    asm volatile("ld.acquire.gpu.global.u32 %0, [%1];" : "=r"(v) : "l"(fg) : "memory");
  else if constexpr (REL == REL_RLX)
    asm volatile("ld.relaxed.cta.shared::cta.u32 %0, [%1];" : "=r"(v) : "r"(fs) : "memory");
  else
    asm volatile("ld.acquire.cta.shared::cta.u32 %0, [%1];" : "=r"(v) : "r"(fs) : "memory");
  return v;
}
// One poll of the consumer: has trial t's hand-off been observed? REL 5: the hand-off barrier's phase t (parity
// t & 1) is complete; the others: the flag holds the trial's value.
template <int REL> DEV bool seen(uint32_t fs, uint64_t fg, uint32_t hb, uint32_t fv, uint32_t par) {
  if constexpr (REL == REL_MBAR) {
    uint32_t ok;
    asm volatile("{\n\t.reg .pred p;\n\tmbarrier.try_wait.parity.relaxed.cluster.shared::cta.b64 p, [%1], %2;\n\t"
                 "selp.u32 %0, 1, 0, p;\n\t}"
                 : "=r"(ok) : "r"(hb), "r"(par) : "memory");
    return ok != 0;
  } else {
    return acquire<REL>(fs, fg) == fv;
  }
}
// Read the flag back after the release, so that every use of the loaded registers depends on something issued
// after the release and ptxas cannot hoist it (and its scoreboard wait) above the release.
template <int REL> DEV uint32_t readback(uint32_t fs, uint64_t fg) {
  uint32_t v;
  if constexpr (REL == REL_GPU)
    asm volatile("ld.volatile.global.u32 %0, [%1];" : "=r"(v) : "l"(fg) : "memory");
  else
    asm volatile("ld.volatile.shared::cta.u32 %0, [%1];" : "=r"(v) : "r"(fs) : "memory");
  return v;
}
DEV void spin(uint32_t c) {
  if (c == 0) return;
  long long s = clock64();
  while ((unsigned long long)(clock64() - s) < c) {
  }
}
DEV void mma(uint32_t d, uint64_t ad, uint64_t bd, uint32_t idesc, uint32_t one) {
  asm volatile("{\n\t.reg .pred p;\n\tsetp.ne.b32 p, %4, 0;\n\t"
               "tcgen05.mma.cta_group::1.kind::f16 [%0], %1, %2, %3, p;\n\t}" ::"r"(d), "l"(ad), "l"(bd), "r"(idesc),
               "r"(one) : "memory");
}
DEV uint32_t mix(uint32_t h) {
  h ^= h >> 15; h *= 0x2C1B3C6Du; h ^= h >> 12; h *= 0x297A2D39u; h ^= h >> 15;
  return h;
}
DEV int bin_of(int g) {
  return (g >= -1024) + (g >= -512) + (g >= -256) + (g >= -128) + (g >= -64) + (g >= -32) + (g >= -16) + (g >= 0) +
         (g >= 16) + (g >= 64) + (g >= 256) + (g >= 1024);
}

#ifndef TMEM_HELPERS_ONLY  // consumer.cu (T1522) includes the helpers above, not this kernel and main
// W 128 holds 128 result registers: 256 threads per CTA (two-CTA geometry, one CTA resident per SM for registers).
template <int ACC, int REL, int POS, int QN, int W, int AF>
__global__ void __launch_bounds__(W == 128 ? 256 : 512, 1) k(Params p) {
  extern __shared__ __align__(1024) uint8_t dsm[];
  __shared__ uint32_t s_taddr;
  __shared__ __align__(8) unsigned long long s_mbar;
  __shared__ __align__(8) unsigned long long s_hmb;  // REL 5's hand-off barrier (32 arrivals per phase)
  __shared__ __align__(128) uint32_t s_flag[32];
  __shared__ __align__(128) uint32_t s_done[32];
  __shared__ __align__(128) uint32_t s_q[32];
  // HS: the producer keeps the store queue's 32 source registers; not with the load queue or width 64 (registers), so
  // those rows have no x32 store queue (SQ 0).
  constexpr bool HS = (ACC == ACC_ST || QN == 0) && W < 64;
  // W 64 and 128: the consumer accesses, and the side that checks checks, the last 16 columns CO to W - 1 only.
  constexpr int CO = W >= 64 ? W - 16 : 0, CW = W - CO;
  uint32_t* rec_td = (uint32_t*)(dsm + SM_REC);  // producer: td per trial
  uint32_t* rec_tc = rec_td + TMAX;              // consumer: tc per trial (0xffffffff: timed out)
  uint32_t* rec_w = rec_tc + TMAX;               // the side that checks: 1 if any lane saw the wrong value
  const int tid = threadIdx.x, w = tid >> 5, lane = tid & 31;
  const uint32_t fs = (uint32_t)__cvta_generic_to_shared(&s_flag[lane]);
  const uint32_t mb = (uint32_t)__cvta_generic_to_shared(&s_mbar);
  const uint32_t hb = (uint32_t)__cvta_generic_to_shared(&s_hmb);
  unsigned* gf = p.gflag + blockIdx.x * 64;
  const uint64_t fg = (uint64_t)__cvta_generic_to_global(gf);
  uint32_t smid;
  asm volatile("mov.u32 %0, %%smid;" : "=r"(smid));
  if (tid < 32) {
    s_q[tid] = 0x5b000000u + (uint32_t)tid;
    s_flag[tid] = 0;
  }
  if (tid == 0) {
    s_done[0] = 0;
    *(volatile unsigned*)gf = 0;
    asm volatile("mbarrier.init.shared::cta.b64 [%0], 1;" ::"r"(mb) : "memory");
    asm volatile("mbarrier.init.shared::cta.b64 [%0], 32;" ::"r"(hb) : "memory");
    unsigned r = atomicAdd(&p.smcount[smid], 1u) + 1u;
    atomicMax(&p.cnt[CNT_RESIDENT], (unsigned long long)r);
  }
  if (w == 0) {
    asm volatile("tcgen05.alloc.cta_group::1.sync.aligned.shared::cta.b32 [%0], %1;" ::"r"(
                     (uint32_t)__cvta_generic_to_shared(&s_taddr)), "r"(p.ncols)
                 : "memory");
    asm volatile("tcgen05.relinquish_alloc_permit.cta_group::1.sync.aligned;" ::: "memory");
  }
  before();
  __syncthreads();
  after();
  const uint32_t ta = s_taddr;
  const uint32_t cell = ta + COL_CELL;
  const uint32_t qbase = ta + (p.qfar ? COL_FAR : COL_NEAR);
  const int T = p.trials;
  // Per-thread counts fit 32 bits (at most 2048 trials of 16 words, 2^16 polls, 2^22 flood iterations).
  uint32_t words = 0, wrong = 0, garbage = 0, tmo = 0, polls = 0, floodit = 0, mmatmo = 0, dt1 = 0, dtd = 0;
  uint32_t sink = 0;
  uint32_t s[32];
  if constexpr (HS) {
#pragma unroll
    for (int j = 0; j < 32; j++)
      asm volatile("ld.volatile.shared::cta.u32 %0, [%1];" : "=r"(s[j]) : "r"((uint32_t)__cvta_generic_to_shared(&s_q[j]))
                   : "memory");
  }

  if (w == 0 || w == 4) {
    // Initial value of the cell, 1 = vold(0), written by the side that writes it in the trials.
    if ((ACC == ACC_LD && w == 4) || (ACC == ACC_ST && w == 0)) {
      stw<W>(cell, 1u);
      wait_st();
    }
    for (int t = 0; t < T; t++) {
      const uint32_t fv = p.base + (uint32_t)t + 1u;
      const uint32_t vold = 2u * (uint32_t)t + 1u, vnew = 2u * (uint32_t)t + 3u;
      before();
      bar1();
      after();
      if (w == 0) {
        // Producer.
        const uint32_t d = p.d0 ? (mix((uint32_t)t * 0x9E3779B1u ^ blockIdx.x * 0x85EBCA77u ^ p.base) & (p.d0 - 1u)) : 0u;
        spin(d);
        if (p.mma) {
          if (lane == 0) {
            const uint32_t sa = (uint32_t)__cvta_generic_to_shared(dsm);
            // K-major, 128-byte swizzle (tmem-lane's encoding); idesc: f32 D, f16 A and B, M = 128, N = 256 at
            // columns 256-511 (512 columns) or N = 64 at 96-159 (256 columns).
            const uint64_t ad = (uint64_t)((sa >> 4) & 16383u) | 0x4000404000010000ull;
            const uint64_t bd = (uint64_t)(((sa + 16384u) >> 4) & 16383u) | 0x4000404000010000ull;
            const bool big = p.ncols == 512;
            const uint32_t dcol = ta + (big ? 256u : 96u), idesc = big ? 0x08400010u : 0x08100010u;
            for (int m = 0; m < p.mma; m++) mma(dcol, ad, bd, idesc, 1u);
          }
          __syncwarp();
        }
        const uint32_t t0 = clk();
        uint32_t t1 = 0;
        if constexpr (POS == POS_C3) { release<REL>(fs, fg, hb, fv); t1 = clk(); }
        uint32_t wbit = 0;
        if constexpr (ACC == ACC_LD) {
          uint32_t q[QN > 0 ? QN : 1][16];
#pragma unroll
          for (int i = 0; i < QN; i++) ld16(qbase + 16u * i, q[i]);
          if constexpr (HS)
            for (int i = 0; i < p.sq; i++) st32v(ta + COL_FAR + 32u * (i & 1), s);
          if constexpr (POS == POS_C2 || POS == POS_CD) { release<REL>(fs, fg, hb, fv); t1 = clk(); }
          if constexpr (POS == POS_CD) spin(p.dr);
          uint32_t r[W];
          ldw<W>(cell, r);
          if constexpr (POS == POS_Q) { wait_ld(); release<REL>(fs, fg, hb, fv); t1 = clk(); }
          if constexpr (POS == POS_F) { wait_ld(); before(); release<REL>(fs, fg, hb, fv); t1 = clk(); }
          if constexpr (POS == POS_C1) { release<REL>(fs, fg, hb, fv); t1 = clk(); wait_ld(); }
          if constexpr (POS == POS_C2 || POS == POS_C3 || POS == POS_CD) wait_ld();
          before();
          const uint32_t td = clk();
          const uint32_t delta = readback<REL>(fs, fg) - fv;
          wait_ld();
#pragma unroll
          for (int j = CO; j < W; j++) {
            const uint32_t x = r[j] + delta;
            words++;
            if (x == vnew) { wrong++; wbit = 1; }
            else if (x != vold) garbage++;
          }
#pragma unroll
          for (int i = 0; i < QN; i++)
#pragma unroll
            for (int j = 0; j < 16; j++) sink += q[i][j] + delta;
          wbit = __any_sync(0xffffffffu, wbit);
          if (lane == 0) { rec_td[t] = td; rec_w[t] = wbit; }
          dtd += td - t0;
        } else {
#pragma unroll
          for (int i = 0; i < QN; i++) st16v(qbase + 16u * i, s);
          if constexpr (HS)
            for (int i = 0; i < p.sq; i++) st32v(ta + COL_FAR + 32u * (i & 1), s);
          if constexpr (POS == POS_C2 || POS == POS_CD) { release<REL>(fs, fg, hb, fv); t1 = clk(); }
          if constexpr (POS == POS_CD) spin(p.dr);
          stw<W>(cell, vnew);
          if constexpr (POS == POS_Q) { wait_st(); release<REL>(fs, fg, hb, fv); t1 = clk(); }
          if constexpr (POS == POS_F) { wait_st(); before(); release<REL>(fs, fg, hb, fv); t1 = clk(); }
          if constexpr (POS == POS_C1) { release<REL>(fs, fg, hb, fv); t1 = clk(); wait_st(); }
          if constexpr (POS == POS_C2 || POS == POS_C3 || POS == POS_CD) wait_st();
          before();
          const uint32_t td = clk();
          if (lane == 0) rec_td[t] = td;
          dtd += td - t0;
        }
        dt1 += t1 - t0;
      } else {
        // Consumer.
        bool ok = false;
        int n = 0;
        do {
          ok = seen<REL>(fs, fg, hb, fv, (uint32_t)t & 1u);
          n++;
        } while (!ok && n < POLL_MAX);
        polls += (uint32_t)n;
        if (!ok) {
          tmo++;
          if (lane == 0) rec_tc[t] = 0xffffffffu;
          continue;
        }
        if constexpr (AF) after();
        const uint32_t tc = clk();
        uint32_t wbit = 0;
        if constexpr (ACC == ACC_LD) {
          stw<CW>(cell + CO, vnew);
          wait_st();
        } else {
          uint32_t r[CW];
          ldw<CW>(cell + CO, r);
          wait_ld();
#pragma unroll
          for (int j = 0; j < CW; j++) {
            words++;
            if (r[j] == vold) { wrong++; wbit = 1; }
            else if (r[j] != vnew) garbage++;
          }
          wbit = __any_sync(0xffffffffu, wbit);
          if (lane == 0) rec_w[t] = wbit;
        }
        if (lane == 0) rec_tc[t] = tc;
      }
    }
    if (w == 0) {
      *(volatile uint32_t*)&s_done[0] = 1u;
      if (p.mma) {
        if (lane == 0) {
          asm volatile("tcgen05.commit.cta_group::1.mbarrier::arrive::one.shared::cluster.b64 [%0];" ::"r"(mb)
                       : "memory");
          uint32_t ok = 0;
          for (int i = 0; i < (1 << 22) && !ok; i++)
            asm volatile("{\n\t.reg .pred q;\n\tmbarrier.try_wait.parity.shared::cta.b64 q, [%1], 0;\n\t"
                         "selp.u32 %0, 1, 0, q;\n\t}"
                         : "=r"(ok) : "r"(mb) : "memory");
          if (!ok) mmatmo++;
        }
        __syncwarp();
      }
    }
  } else {
    const bool fw = (p.flood == 3) || ((p.flood == 1 || p.flood == 2) && (w & 3) == 0);
    if (fw) {
      const uint32_t fa = ta + ((uint32_t)((w & 3) * 32) << 16) + COL_FLOOD;
      unsigned it = 0;
      while (it < FLOOD_CAP) {
        if (*(volatile uint32_t*)&s_done[0]) break;
        if (p.flood == 2) {
          st16(fa, it);
          st16(fa + 16u, it);
          st16(fa, it + 1u);
          st16(fa + 16u, it + 1u);
          wait_st();
        } else {
          uint32_t a[32];
          ld32(fa, a);
          wait_ld();
#pragma unroll
          for (int j = 0; j < 32; j++) sink += a[j];
        }
        it++;
      }
      if (lane == 0) floodit += it;
    }
  }
  if constexpr (HS) {
#pragma unroll
    for (int j = 0; j < 32; j++) sink += s[j];
  }
  before();
  __syncthreads();
  after();
  if (w == 0) asm volatile("tcgen05.dealloc.cta_group::1.sync.aligned.b32 %0, %1;" ::"r"(ta), "r"(p.ncols) : "memory");
  // Pending probe: warp 0 bins each trial by gap = tc - td.
  if (w == 0) {
    uint32_t bins[NBIN], wbins[NBIN], wtr = 0;
#pragma unroll
    for (int b = 0; b < NBIN; b++) bins[b] = wbins[b] = 0;
    for (int t = lane; t < T; t += 32) {
      if (rec_tc[t] == 0xffffffffu) continue;
      const int b = bin_of((int)(rec_tc[t] - rec_td[t]));
      const uint32_t wb = rec_w[t];
#pragma unroll
      for (int i = 0; i < NBIN; i++) {
        if (i == b) { bins[i]++; wbins[i] += wb; }
      }
      wtr += wb;
    }
#pragma unroll
    for (int b = 0; b < NBIN; b++) {
      if (bins[b]) atomicAdd(&p.cnt[CNT_BIN + b], (unsigned long long)bins[b]);
      if (wbins[b]) atomicAdd(&p.cnt[CNT_WBIN + b], (unsigned long long)wbins[b]);
    }
    if (wtr) atomicAdd(&p.cnt[CNT_WTRIALS], (unsigned long long)wtr);
  }
  if (w == 0 && lane == 0) {
    atomicAdd(&p.cnt[CNT_TRIALS], (unsigned long long)T);
    atomicAdd(&p.cnt[CNT_DT1], (unsigned long long)dt1);
    atomicAdd(&p.cnt[CNT_DTD], (unsigned long long)dtd);
  }
  typedef unsigned long long u64;
  if (words) atomicAdd(&p.cnt[CNT_WORDS], (u64)words);
  if (wrong) atomicAdd(&p.cnt[CNT_WRONG], (u64)wrong);
  if (garbage) atomicAdd(&p.cnt[CNT_GARBAGE], (u64)garbage);
  if (tmo && lane == 0) atomicAdd(&p.cnt[CNT_TMO], (u64)tmo);
  if (polls && lane == 0) atomicAdd(&p.cnt[CNT_POLLS], (u64)polls);
  if (floodit) atomicAdd(&p.cnt[CNT_FLOODIT], (u64)floodit);
  if (mmatmo) atomicAdd(&p.cnt[CNT_MMATMO], (u64)mmatmo);
  if (sink == 0xdeadbeefu) atomicAdd(&p.cnt[CNT_SINK], 1ull);
  if (tid == 0) atomicSub(&p.smcount[smid], 1u);
}

typedef void (*KFn)(Params);
static KFn table[2][NREL][NPOS][2][4][2];  // [acc][rel][pos][qn 0|4][w 1|16|64|128][af 0|1]

template <int ACC, int REL, int POS, int AF> static void fill3() {
  table[ACC][REL][POS][0][0][AF] = k<ACC, REL, POS, 0, 1, AF>;
  table[ACC][REL][POS][1][0][AF] = k<ACC, REL, POS, 4, 1, AF>;
  if constexpr (REL != REL_GPU) {
    table[ACC][REL][POS][0][1][AF] = k<ACC, REL, POS, 0, 16, AF>;
    table[ACC][REL][POS][1][1][AF] = k<ACC, REL, POS, 4, 16, AF>;
  }
  if constexpr (REL == REL_CTA || REL == REL_MBAR || REL == REL_RLX) {
    table[ACC][REL][POS][0][2][AF] = k<ACC, REL, POS, 0, 64, AF>;
    table[ACC][REL][POS][0][3][AF] = k<ACC, REL, POS, 0, 128, AF>;
  }
}
template <int ACC, int REL> static void fill2() {
  fill3<ACC, REL, POS_Q, 1>(); fill3<ACC, REL, POS_F, 1>(); fill3<ACC, REL, POS_C1, 1>();
  fill3<ACC, REL, POS_C2, 1>(); fill3<ACC, REL, POS_C3, 1>(); fill3<ACC, REL, POS_CD, 1>();
  if constexpr (REL == REL_MBAR || REL == REL_RLX) { fill3<ACC, REL, POS_Q, 0>(); fill3<ACC, REL, POS_F, 0>(); }
}
template <int ACC> static void fill1() {
  fill2<ACC, REL_CTA>(); fill2<ACC, REL_FENCE>(); fill2<ACC, REL_ATOM>(); fill2<ACC, REL_CLUSTER>();
  fill2<ACC, REL_GPU>();
  if constexpr (ACC == ACC_ST) { fill2<ACC, REL_MBAR>(); fill2<ACC, REL_RLX>(); }
}

static int find(const char* s, const char* const* names, int n) {
  for (int i = 0; i < n; i++)
    if (!strcmp(s, names[i])) return i;
  return -1;
}

#define CK(x)                                                                                    \
  do {                                                                                           \
    cudaError_t e_ = (x);                                                                        \
    if (e_ != cudaSuccess) {                                                                     \
      printf("CUDA error %s at line %d\n", cudaGetErrorString(e_), __LINE__);                    \
      fflush(stdout);                                                                            \
      _exit(1);                                                                                  \
    }                                                                                            \
  } while (0)

// One row per line of the file named by argv[1] (or stdin):
//   acc pos rel qn w geom qfar sq mma flood d0 dr launches trials [af]
// e.g. "ld Q cta 4 1 1 0 0 0 0 256 0 16 2048"; af (default 1) 0 drops the consumer's after-fence.
int main(int argc, char** argv) {
  fill1<ACC_LD>();
  fill1<ACC_ST>();
  int dev = 0, nsm = 0, drv = 0;
  CK(cudaGetDevice(&dev));
  CK(cudaDeviceGetAttribute(&nsm, cudaDevAttrMultiProcessorCount, dev));
  CK(cudaDriverGetVersion(&drv));
  cudaDeviceProp prop;
  CK(cudaGetDeviceProperties(&prop, dev));
  printf("device %s sm=%d.%d nsm=%d driver_api=%d smem_per_sm=%zu\n", prop.name, prop.major, prop.minor, nsm, drv,
         (size_t)prop.sharedMemPerMultiprocessor);
  unsigned long long* cnt;
  unsigned *gflag, *smcount;
  CK(cudaMalloc(&cnt, CNT_N * sizeof(unsigned long long)));
  CK(cudaMalloc(&gflag, (size_t)4 * nsm * 64 * sizeof(unsigned)));
  CK(cudaMalloc(&smcount, 1024 * sizeof(unsigned)));
  CK(cudaMemset(gflag, 0, (size_t)4 * nsm * 64 * sizeof(unsigned)));
  char line[512];
  unsigned launch_no = 0;
  FILE* in = argc > 1 ? fopen(argv[1], "r") : stdin;
  if (!in) { printf("cannot open the row file\n"); return 2; }
  while (fgets(line, sizeof line, in)) {
    char acc_s[8], pos_s[8], rel_s[16];
    int qn, wd, geom, qfar, sq, nmma, flood, launches, trials, af = 1;
    unsigned d0, dr;
    if (line[0] == '#' || line[0] == '\n') continue;
    const int nf = sscanf(line, "%7s %7s %15s %d %d %d %d %d %d %d %u %u %d %d %d", acc_s, pos_s, rel_s, &qn, &wd, &geom,
                          &qfar, &sq, &nmma, &flood, &d0, &dr, &launches, &trials, &af);
    if (nf != 14 && nf != 15) {
      printf("bad row: %s", line);
      continue;
    }
    int acc = find(acc_s, ACC_NAME, 2), pos = find(pos_s, POS_NAME, NPOS), rel = find(rel_s, REL_KEY, NREL);
    int qi = qn == 0 ? 0 : qn == 4 ? 1 : -1, wi = wd == 1 ? 0 : wd == 16 ? 1 : wd == 64 ? 2 : wd == 128 ? 3 : -1;
    if (acc < 0 || pos < 0 || rel < 0 || qi < 0 || wi < 0 || (geom != 1 && geom != 2) || (d0 & (d0 - 1)) || (af != 0 && af != 1) ||
        trials < 1 || trials > TMAX || (geom == 2 && (flood == 1 || flood == 2)) || (acc == 0 && qn && sq) || (wd >= 64 && sq) || (wd == 128 && (geom != 2 || nmma)) ||
        !table[acc][rel][pos][qi][wi][af]) {
      printf("unsupported row: %s", line);
      continue;
    }
    KFn f = table[acc][rel][pos][qi][wi][af];
    const int threads = geom == 1 ? 512 : 256;
    const int grid = geom == 1 ? nsm : 2 * nsm;
    // 1 CTA/SM: 120 KiB dynamic; 2 CTAs/SM: 80 KiB (2c <= 228 KiB < 3c with 1 KiB reserved per CTA).
    const int smem = geom == 1 ? 120 * 1024 : 80 * 1024;
    const unsigned ncols = geom == 1 ? 512 : 256;
    CK(cudaFuncSetAttribute((const void*)f, cudaFuncAttributeMaxDynamicSharedMemorySize, smem));
    unsigned long long tot[CNT_N] = {0};
    double ms_total = 0;
    for (int l = 0; l < launches; l++) {
      CK(cudaMemset(cnt, 0, CNT_N * sizeof(unsigned long long)));
      CK(cudaMemset(smcount, 0, 1024 * sizeof(unsigned)));
      Params p{cnt, gflag, smcount, trials, qfar, sq, nmma, flood, d0, dr, (++launch_no) << 20, ncols};
      cudaEvent_t e0, e1;
      CK(cudaEventCreate(&e0));
      CK(cudaEventCreate(&e1));
      CK(cudaEventRecord(e0));
      f<<<grid, threads, smem>>>(p);
      CK(cudaGetLastError());
      CK(cudaEventRecord(e1));
      auto t0 = std::chrono::steady_clock::now();
      for (;;) {
        cudaError_t q = cudaEventQuery(e1);
        if (q == cudaSuccess) break;
        if (q != cudaErrorNotReady) CK(q);
        if (std::chrono::steady_clock::now() - t0 > std::chrono::seconds(20)) {
          printf("WATCHDOG: launch exceeded 20 s: %s", line);
          fflush(stdout);
          _exit(124);
        }
        usleep(200);
      }
      float ms = 0;
      CK(cudaEventElapsedTime(&ms, e0, e1));
      ms_total += ms;
      CK(cudaEventDestroy(e0));
      CK(cudaEventDestroy(e1));
      unsigned long long h[CNT_N];
      CK(cudaMemcpy(h, cnt, sizeof h, cudaMemcpyDeviceToHost));
      for (int i = 0; i < CNT_N; i++)
        if (i == CNT_RESIDENT) tot[i] = h[i] > tot[i] ? h[i] : tot[i];
        else tot[i] += h[i];
    }
    const double tr = tot[CNT_TRIALS] ? (double)tot[CNT_TRIALS] : 1.0;
    printf("row acc=%s pos=%s rel=%s qn=%d w=%d geom=%d qfar=%d sq=%d mma=%d flood=%d d0=%u dr=%u af=%d launches=%d | "
           "trials=%llu words=%llu wrong=%llu wrong_trials=%llu garbage=%llu tmo=%llu polls=%llu floodit=%llu "
           "resident_max=%llu mmatmo=%llu rel_issue=%.1f done=%.1f ms=%.1f | gap_bins=",
           ACC_NAME[acc], POS_NAME[pos], REL_KEY[rel], qn, wd, geom, qfar, sq, nmma, flood, d0, dr, af, launches,
           tot[CNT_TRIALS], tot[CNT_WORDS], tot[CNT_WRONG], tot[CNT_WTRIALS], tot[CNT_GARBAGE], tot[CNT_TMO],
           tot[CNT_POLLS], tot[CNT_FLOODIT], tot[CNT_RESIDENT], tot[CNT_MMATMO], tot[CNT_DT1] / tr, tot[CNT_DTD] / tr,
           ms_total);
    for (int b = 0; b < NBIN; b++) printf("%s%llu", b ? "," : "", tot[CNT_BIN + b]);
    printf(" wrong_bins=");
    for (int b = 0; b < NBIN; b++) printf("%s%llu", b ? "," : "", tot[CNT_WBIN + b]);
    printf("\n");
    fflush(stdout);
  }
  printf("done\n");
  return 0;
}
#endif  // TMEM_HELPERS_ONLY
