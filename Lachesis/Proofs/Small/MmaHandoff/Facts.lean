import Proofs.Small.MmaHandoff.Kernel
import Proofs.Kit.Round
import Proofs.Kit.Commit
import Proofs.Kit.Copy
import Proofs.Kit.Shape
import Proofs.Kit.Warp.Sites

/-!
# The multiply hand-off: the execution level

What an execution of `MmaHandoff`'s launch holds, from its threads' runs stopped anywhere, toward `output`, `no_fault`
and `defined`:

- **A run stopped anywhere** (the annotation at any line, `MmaHandoff.ann`; `th_ann`): its events by position and the
  records that start a unit (`Shaped`, `shape`: each event of its position's `Shape`, each such record a `UnitRec`);
  its records up to its length (`Upto0`, `Upto1`, `upto0`, `upto1`: each milestone of the annotation the run has passed,
  a meeting passed where a record follows it, heads its records); its barrier rounds (`bar_rounds`) and fences
  (`run_has`) where it passed them. A run that exits is complete (`Full`, the annotation at line 44, `th_full`;
  `full_len`); every run has at most 89 records (`bounded`).
- **An execution's events** (`Prog.Executes` with runs stopped anywhere): a thread's event is of its position's shape
  (`own_shape`), and one where that shape has one (`own_unique`); a unit event is the multiply's read of an operand or
  its one write of D, the commit's arrive-on (its only one, `commit_unique`) or a lane's `tcgen05.ld` read
  (`unit_shape`).
- **Writers and readers**: a Tensor Memory cell's writers are the grant, the free and the multiply's write of D
  (`cell_writer`), each one event over all its cells; `full`'s are its init and the commit's arrive-on (`full_writer`);
  its readers are strong, generic and read its eight bytes (`full_reader`; the multiply reads only the block's bytes,
  `mma_reads_tile`), all in CTA 0 (`cta_full`).
- **The barrier's word** (`env.bar 0`, one word with phases, `Round.lean`): a run arrives and waits at it at records
  `bp 0 t` and `bp 1 t` where it passes them (`bar_rounds`, `bar_at`), its arrival's index `ι` 0 then 1; the word is
  `Exec.BarWord` (`bar_word`), so where any thread's wait of index `m` returned, every thread made its arrival of index
  `m` (`arr_at`), and an access before a thread's arrival of index `m` is caused before an access after any thread's
  wait of index `m` (`BarWord.publish`).
- **Orders through it**: lane 0's `mbarrier.init` is caused before every read of `full` (`init_cause`: a lane's wait
  loop by the first barrier, the commit's arrive-on by D-INIT, `Exec.MbarInitSignal`, the init reaching the commit's issue
  through the barrier and thread 32's after-fence); the grant before the multiply's write of D (`grant_cause`); a lane's
  read of a cell before lane 0's free (`free_cause`: `tcgen05.wait::ld`, before-fence, the second barrier, after-fence).
- **The lane reads D** (`lane_rf`): a lane's `tcgen05.ld` read of a cell the multiply wrote reads from that write
  (`Exec.rf_between`), the multiply's unit holding one write (`mma_write_unique`).
- **The hand-off** (`handoff`): the multiply's write of D is caused before each lane's `tcgen05.ld` read, through
  `Proofs/Kit/Commit.lean`'s `mb_rep_after_fence`.
- **What the multiply computes** (`dot`): the lane word `output` gives, as `Mma.arith`'s function of the fill;
  `dot_zero`, `dot_one` decide two fills. The multiply's reads are the block's bytes (`mma_reads_tile`), byte `j` of
  row `r`'s element `k` the block's byte `16·(r mod 8) + 2·k mod 16 + j` (`mma_reads_at`, from `Env.mmaReads` and the
  descriptor).

Proved in `Output.lean`: the address word's, the parameters' and the block's reads-from, and `output`; the rest
of the claim in the modules `MmaHandoff.claim` imports.
-/

namespace Lachesis.MmaHandoff

open Lachesis Lachesis.Front Lachesis.Exec

set_option linter.unusedSectionVars false

/-! ## A run's events -/

/-- **A complete run's records**: the annotation at the exited line. -/
def Full (env : Env Reg Loc) (t : Nat) (rs : List (StepOut Loc)) : Prop := ∃ s, ann env t 44 s rs

/-- Lane 0's records from `mbarrier.init` on are one more than another lane's of warp 0. -/
def o0 (t : Nat) : Nat := if t = 0 then 1 else 0

/-- Thread 32's records from its multiply on are nine more than another lane's of warp 1. -/
def o32 (t : Nat) : Nat := if t = 32 then 9 else 0

/-- The events of the lane's `m`-th meeting at line `c` offering `x` (`sync`), from stage `k0`: the meeting, the warp
arrival, the warp wait. -/
def SyncEv (env : Env Reg Loc) (m c x k0 k j : Nat) (y : Ev Loc) : Prop :=
  (k = k0 ∧ j = 0 ∧ ∃ i, y = .meet (env.meet m) { site := c, arg := x } i) ∨
  (k = k0 ∧ j = 1 ∧ ∃ u0, y = .acc ⟨[env.meet m], .rmw .weak .rendezvousArrive none u0⟩) ∨
  (k = k0 + 1 ∧ j = 0 ∧ ∃ w0, y = .acc ⟨[env.meet m], .read .weak (.wait (.reached env.peers)) w0⟩)

/-- The events of a `bar.sync 0` at the lane's `m`-th meeting, line `c` (`barRec`): the warp's rendezvous, the arrival
at the barrier's word and the wait for a phase. -/
def BarEv (env : Env Reg Loc) (m c k j : Nat) (y : Ev Loc) : Prop :=
  SyncEv env m c 0 0 k j y ∨
  (k = 2 ∧ j = 0 ∧ ∃ u, y = .acc ⟨[env.bar 0], .rmw (.strong (.relaxed, .release) .cta) (.bar (0, none) 0 env.ctaSize (weight env)) none u⟩) ∨
  (k = 3 ∧ j = 0 ∧ ∃ q w, y = .acc ⟨[env.bar 0], .read (.strong .acquire .cta) (.wait (.past q)) w⟩)

/-- **What a warp-0 thread's event is**, by its position: the allocation (its rendezvous, meeting 0; lane 0's allocator
read, grant of the cells and store of the address), the fill word's load, the block's store and the proxy fence, lane
0's `mbarrier.init`; the first `bar.sync 0` (meeting 1) and the address's load; the wait loop, the after-fence,
`tcgen05.ld` (its issue and rendezvous, meeting 2), `tcgen05.wait::ld` (its rendezvous, meeting 3, and completion
wait), the output pointer's load, the output store, the before-fence; the second `bar.sync 0` (meeting 4), the
after-fence, the free (its rendezvous, meeting 5; lane 0's frees); the exit. -/
def Shape0 (env : Env Reg Loc) (t i k j : Nat) (y : Ev Loc) : Prop :=
  (i = 3 ∧ SyncEv env 0 3 (Nat.pair 32 1160) 0 k j y) ∨
  (t = 0 ∧ i = 3 ∧ k = 2 ∧ j = 0 ∧ ∃ b v, y = .acc ⟨[.alloc 0], .rmw .weak (.alloc b 1) (some (.wait (.room 1))) v⟩) ∨
  (t = 0 ∧ i = 3 ∧ k = 3 ∧ j = 0 ∧ ∃ b cs u, env.span (32 * b) 128 32 = some cs ∧
    y = .acc ⟨cs, .rmw .weak (.alloc b 1) none u⟩) ∨
  (t = 0 ∧ i = 3 ∧ k = 4 ∧ j = 0 ∧ ∃ b, y = .acc ⟨ta4, .write .weak (32 * b)⟩) ∨
  (t = 0 ∧ i = 3 ∧ k = 5 ∧ j = 0 ∧ ∃ w, y = .acc ⟨[env.meet 0], .rmw .weak .rendezvousArrive none w⟩) ∨
  (i = 3 ∧ k = 2 + 4 * o0 t ∧ j = 0 ∧ ∃ w', y = .acc ⟨[env.meet 0], .read .weak (.wait (.reached (env.peers + 1))) w'⟩) ∨
  (i = 4 ∧ k = 0 ∧ j = 0 ∧ ∃ q, y = .acc ⟨q4, .read .weak .ret q⟩) ∨
  (i = 8 ∧ k = 0 ∧ j = 0 ∧ ∃ n, y = .acc ⟨tile4 t, .write .weak n⟩) ∨
  (i = 9 ∧ k = 0 ∧ j = 0 ∧ y = .fence (.proxy (.sp .shared))) ∨
  (t = 0 ∧ i = 12 ∧ k = 0 ∧ j = 0 ∧ y = .acc ⟨full8, .fresh c1⟩) ∨
  (i = 12 + o0 t ∧ BarEv env 1 13 k j y) ∨
  (i = 13 + o0 t ∧ k = 0 ∧ j = 0 ∧ ∃ va, y = .acc ⟨ta4, .read .weak .ret va⟩) ∨
  (i = 15 + o0 t ∧ k = 0 ∧ j = 0 ∧ ∃ v, y = .acc ⟨full8, .read (.strong .relaxed .cta) (.test (.parity false)) v⟩) ∨
  (i = 15 + o0 t ∧ k = 1 ∧ j = 0 ∧ ∃ w, y = .acc ⟨full8, .read (.strong .acquire .cta) (.wait (.parity false)) w⟩) ∨
  (i = 16 + o0 t ∧ k = 0 ∧ j = 0 ∧ y = .fence .tcAfter) ∨
  (i = 17 + o0 t ∧ k = 0 ∧ j = 0 ∧ y = .issue .tcLd) ∨
  (i = 17 + o0 t ∧ ∃ a, SyncEv env 2 18 a 1 k j y) ∨
  (i = 18 + o0 t ∧ SyncEv env 3 19 0 0 k j y) ∨
  (i = 18 + o0 t ∧ k = 2 ∧ j = 0 ∧ y = .asyncWait (.tc false)) ∨
  (i = 19 + o0 t ∧ k = 0 ∧ j = 0 ∧ ∃ vp, y = .acc ⟨p8, .read .weak .ret vp⟩) ∨
  (i = 23 + o0 t ∧ k = 0 ∧ j = 0 ∧ ∃ np ls n, env.bytes (.sp .global) 4 4 ((np + t * 4) % 2 ^ 64) = some ls ∧
    y = .acc ⟨ls, .write .weak n⟩) ∨
  (i = 24 + o0 t ∧ k = 0 ∧ j = 0 ∧ y = .fence .tcBefore) ∨
  (i = 25 + o0 t ∧ BarEv env 4 26 k j y) ∨
  (i = 26 + o0 t ∧ k = 0 ∧ j = 0 ∧ y = .fence .tcAfter) ∨
  (i = 27 + o0 t ∧ ∃ a, SyncEv env 5 28 (Nat.pair 32 a) 0 k j y) ∨
  (t = 0 ∧ i = 28 ∧ k = 2 ∧ j = 0 ∧ ∃ a v, y = .acc ⟨[.alloc 0], .rmw .weak (.dealloc a 1) none v⟩) ∨
  (t = 0 ∧ i = 28 ∧ k = 2 ∧ j = 1 ∧ ∃ a cs u, env.span a 128 32 = some cs ∧
    y = .acc ⟨cs, .rmw .weak (.dealloc a 1) none u⟩) ∨
  (i = 28 + o0 t ∧ k = 0 ∧ j = 0 ∧ y = .exit)

/-- **What a warp-1 thread's event is**, by its position: the first `bar.sync 0` (meeting 0) and the address's load;
thread 32's after-fence, multiply issue and commit issue; the second `bar.sync 0` (meeting 1); the exit. -/
def Shape1 (env : Env Reg Loc) (t i k j : Nat) (y : Ev Loc) : Prop :=
  (i = 3 ∧ BarEv env 0 13 k j y) ∨
  (i = 4 ∧ k = 0 ∧ j = 0 ∧ ∃ va, y = .acc ⟨ta4, .read .weak .ret va⟩) ∨
  (t = 32 ∧ i = 8 ∧ k = 0 ∧ j = 0 ∧ y = .fence .tcAfter) ∨
  (t = 32 ∧ i = 15 ∧ k = 0 ∧ j = 0 ∧ ∃ a, y = .issue (.mma a (128, 8))) ∨
  (t = 32 ∧ i = 16 ∧ k = 0 ∧ j = 0 ∧ y = .issue .commit) ∨
  (i = 8 + o32 t ∧ BarEv env 1 41 k j y) ∨
  (i = 9 + o32 t ∧ k = 0 ∧ j = 0 ∧ y = .exit)

/-- **What a thread's event is**, by its position, its warp's. -/
def Shape (env : Env Reg Loc) (t i k j : Nat) (y : Ev Loc) : Prop :=
  (t < 32 ∧ Shape0 env t i k j y) ∨ (32 ≤ t ∧ Shape1 env t i k j y)

/-- **The records that start a unit**: thread 32's multiply (record 15) and commit (record 16), and a warp-0 lane's
`tcgen05.ld` (record `17 + o0 t`), its meeting held or failed. -/
def UnitRec (env : Env Reg Loc) (t n : Nat) (r : StepOut Loc) : Prop :=
  (t = 32 ∧ ((n = 15 ∧ ∃ a rd ds vs ws, MmaOk env a rd ds vs ws ∧ r = mmaR a rd ds vs ws) ∨ (n = 16 ∧ ∃ w, r = commit w))) ∨
  (t < 32 ∧ n = 17 + o0 t ∧ ∃ a ls x m, env.tcCells .s32x32b false 1 a 0 = some ls ∧ Loaded 4 x m ∧
    ((∃ i u0 w0, r = tld env a i u0 w0 ls x m) ∨ ∃ i, r = tldBad env a i ls x m))

/-- **Records `rs` numbered from `n` are of the thread's shape**: each event of its position's (`Shape`), each record
with a unit one of `UnitRec`. -/
def Shaped (env : Env Reg Loc) (t n : Nat) (rs : List (StepOut Loc)) : Prop :=
  (∀ i k j y, (i, k, j, y) ∈ posFrom n rs → Shape env t i k j y) ∧
  ∀ r i, (r, i) ∈ rs.zipIdx n → r.unit ≠ [] → UnitRec env t i r

theorem Shaped.append {env : Env Reg Loc} {t n : Nat} {a b : List (StepOut Loc)} (ha : Shaped env t n a)
    (hb : Shaped env t (n + a.length) b) : Shaped env t n (a ++ b) := by
  refine ⟨fun i k j y hp => ?_, fun r i hp => ?_⟩
  · rw [posFrom_append, List.mem_append] at hp
    exact hp.elim (ha.1 _ _ _ _) (hb.1 _ _ _ _)
  · rw [List.zipIdx_append, List.mem_append] at hp
    exact hp.elim (ha.2 _ _) (hb.2 _ _)

set_option hygiene false in
/-- Splits written-out records by position and closes each by the shape there. -/
macro "shp " "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  refine ⟨fun i k j y hp => ?_, fun r i hp hu => ?_⟩
  · simp only [posFrom, List.cons_append, List.nil_append, List.append_assoc, e, alloc, dealloc, grant, sync, barRec,
      badRec, met1, ld, st, fn, ini, wt, tld, tldBad, twt, ex, mmaR, commit, ite_true, ite_false, List.zipIdx_cons,
      List.zipIdx_nil, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil,
      List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, zero_add, Nat.reduceAdd, o0, o32, m14,
      ↓reduceIte, $hs,*] at hp
    repeat (rcases hp with ⟨rfl, rfl, rfl, rfl⟩ | hp; · first
      | (simp [Shape, Shape0, Shape1, SyncEv, BarEv, o0, o32, $hs,*]; done)
      | (simp [Shape, Shape0, Shape1, SyncEv, BarEv, o0, o32, $hs,*]; exact ⟨_, ‹_›⟩))
    all_goals first
      | (obtain ⟨rfl, rfl, rfl, rfl⟩ := hp; first
          | (simp [Shape, Shape0, Shape1, SyncEv, BarEv, o0, o32, $hs,*]; done)
          | (simp [Shape, Shape0, Shape1, SyncEv, BarEv, o0, o32, $hs,*]; exact ⟨_, ‹_›⟩))
      | (simp at hp)
  · simp only [List.cons_append, List.nil_append, List.append_assoc, List.zipIdx_cons, List.zipIdx_nil,
      List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, zero_add, Nat.reduceAdd, m14, ↓reduceIte, $hs,*] at hp
    repeat (rcases hp with ⟨rfl, rfl⟩ | hp; · first
      | (simp [e, alloc, dealloc, grant, sync, barRec, badRec, met1, ld, st, fn, ini, wt, twt, ex] at hu; done)
      | exact .inr ⟨by omega, by omega, _, _, _, _, ‹_›, ‹_›, .inl ⟨_, _, _, rfl⟩⟩
      | exact .inr ⟨by omega, by omega, _, _, _, _, ‹_›, ‹_›, .inr ⟨_, rfl⟩⟩
      | exact .inl ⟨rfl, .inl ⟨by omega, _, _, _, _, _, ‹_›, rfl⟩⟩
      | exact .inl ⟨rfl, .inr ⟨by omega, _, rfl⟩⟩)
    all_goals first
      | (obtain ⟨rfl, rfl⟩ := hp; first
          | (simp [e, alloc, dealloc, grant, sync, barRec, badRec, met1, ld, st, fn, ini, wt, twt, ex] at hu; done)
          | exact .inr ⟨by omega, by omega, _, _, _, _, ‹_›, ‹_›, .inl ⟨_, _, _, rfl⟩⟩
          | exact .inr ⟨by omega, by omega, _, _, _, _, ‹_›, ‹_›, .inr ⟨_, rfl⟩⟩
          | exact .inl ⟨rfl, .inl ⟨by omega, _, _, _, _, _, ‹_›, rfl⟩⟩
          | exact .inl ⟨rfl, .inr ⟨by omega, _, rfl⟩⟩)
      | (simp at hp)))

set_option maxHeartbeats 2000000 in
theorem A4.shaped {env : Env Reg Loc} {t : Nat} {rs : List (StepOut Loc)} (h : A4 env t rs) (ht : t < 32) :
    Shaped env t 0 rs ∧ rs.length = 4 := by
  obtain ⟨ii, u0, w0, b, v, u, cs, w, w', hc, rfl⟩ := h
  refine ⟨?_, rfl⟩
  by_cases h0 : t = 0
  · subst h0
    have hc4 := (hc rfl).2
    shp [hc4]
  · shp [h0, ht]

set_option maxHeartbeats 2000000 in
theorem F14.shaped {env : Env Reg Loc} {t : Nat} {rs : List (StepOut Loc)} (h : F14 env t rs) :
    Shaped env t 0 rs ∧ rs.length = if t < 32 then 12 + o0 t else 3 := by
  unfold F14 at h
  by_cases ht : t < 32
  · rw [if_pos ht] at h
    obtain ⟨rs0, q, n, hA, -, rfl⟩ := h
    obtain ⟨h1, h2⟩ := hA.shaped ht
    rw [List.append_assoc]
    refine ⟨h1.append ?_, ?_⟩
    · rw [h2]
      by_cases h0 : t = 0
      · subst h0; shp []
      · shp [h0, ht]
    · by_cases h0 : t = 0 <;> simp [h2, o0, h0, ht]
  · rw [if_neg ht] at h
    subst h
    exact ⟨⟨fun i k j y hp => by simp [posFrom, e] at hp, fun r i hp hu => by
      simp only [List.zipIdx_cons, List.zipIdx_nil, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp
      rcases hp with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [e] at hu⟩, by simp [ht]⟩

set_option maxHeartbeats 2000000 in
theorem B15.shaped {env : Env Reg Loc} {t a : Nat} {rs : List (StepOut Loc)} (h : B15 env t a rs) :
    Shaped env t 0 rs ∧ rs.length = if t < 32 then 14 + o0 t else 5 := by
  obtain ⟨rs0, i, u0, w0, u, w, va, hF, -, rfl⟩ := h
  obtain ⟨h1, h2⟩ := hF.shaped
  refine ⟨h1.append ?_, ?_⟩
  · rw [h2]
    by_cases ht : t < 32
    · by_cases h0 : t = 0
      · subst h0; shp []
      · shp [h0, ht]
    · have ht' : 32 ≤ t := by omega
      shp [ht, ht']
  · by_cases ht : t < 32
    · by_cases h0 : t = 0 <;> simp [h2, o0, h0, ht]
    · simp [h2, ht]

set_option maxHeartbeats 2000000 in
theorem L19.shaped {env : Env Reg Loc} {t a m : Nat} {rs : List (StepOut Loc)} (h : L19 env t a m rs) (ht : t < 32) :
    Shaped env t 0 rs ∧ rs.length = 18 + o0 t := by
  obtain ⟨rs0, v, w, i, u0, w0, ls, x, hB, hls, hx, rfl⟩ := h
  obtain ⟨h1, h2⟩ := hB.shaped
  simp only [ht, ↓reduceIte] at h2
  refine ⟨h1.append ?_, ?_⟩
  · rw [h2]
    by_cases h0 : t = 0
    · subst h0; shp []
    · shp [h0, ht]
  · simp [h2]; omega

set_option maxHeartbeats 2000000 in
theorem S27.shaped {env : Env Reg Loc} {t a : Nat} {rs : List (StepOut Loc)} (h : S27 env t a rs) (ht : t < 32) :
    Shaped env t 0 rs ∧ rs.length = 25 + o0 t := by
  obtain ⟨rs0, m, i, u0, w0, vp, np, ls, hL, -, hls, rfl⟩ := h
  obtain ⟨h1, h2⟩ := hL.shaped ht
  refine ⟨h1.append ?_, ?_⟩
  · rw [h2]
    by_cases h0 : t = 0
    · subst h0
      simp only [zero_mul, add_zero] at hls
      shp [hls]
    · shp [h0, ht, hls]
  · simp [h2]; omega

set_option maxHeartbeats 2000000 in
theorem D29.shaped {env : Env Reg Loc} {t a : Nat} {rs : List (StepOut Loc)} (h : D29 env t a rs) (ht : t < 32) :
    Shaped env t 0 rs ∧ rs.length = 28 + o0 t := by
  obtain ⟨rs0, i, u0, w0, u, w, i', u0', w0', v, u', cs, hS, hcs, rfl⟩ := h
  obtain ⟨h1, h2⟩ := hS.shaped ht
  refine ⟨h1.append ?_, ?_⟩
  · rw [h2]
    by_cases h0 : t = 0
    · subst h0
      have hc := hcs rfl
      shp [hc]
    · shp [h0, ht]
  · simp [h2]; omega

set_option maxHeartbeats 2000000 in
theorem W42.shaped {env : Env Reg Loc} {t : Nat} {rs : List (StepOut Loc)} (h : W42 env t rs) (ht : 32 ≤ t) :
    Shaped env t 0 rs ∧ rs.length = 8 + o32 t := by
  obtain ⟨a, rs0, hB, hW⟩ := h
  obtain ⟨h1, h2⟩ := hB.shaped
  simp only [show ¬t < 32 by omega, ↓reduceIte] at h2
  by_cases h32 : t = 32
  · simp only [h32, ↓reduceIte] at hW
    obtain ⟨rd, ds, vs, ws, w, hok, rfl⟩ := hW
    subst h32
    refine ⟨h1.append ?_, by simp [h2, o32]⟩
    rw [h2]; shp []
  · simp only [h32, ↓reduceIte] at hW
    subst hW
    refine ⟨h1.append ?_, by simp [h2, o32, h32]⟩
    have ht' : ¬t < 32 := by omega
    rw [h2]; shp [h32, ht, ht']

set_option maxHeartbeats 2000000 in
theorem Q42.shaped {env : Env Reg Loc} {t : Nat} {rs : List (StepOut Loc)} (h : Q42 env t rs) (ht : 32 ≤ t) :
    Shaped env t 0 rs ∧ rs.length = 9 + o32 t := by
  obtain ⟨rs0, i, u0, w0, u, w, hW, rfl⟩ := h
  obtain ⟨h1, h2⟩ := hW.shaped ht
  refine ⟨h1.append ?_, by simp [h2]; omega⟩
  rw [h2]
  by_cases h32 : t = 32
  · subst h32; shp [ht]
  · have ht' : ¬t < 32 := by omega
    shp [h32, ht, ht']

set_option hygiene false in
/-- Closes the records past a milestone: by the lane's tests. -/
macro "ext_sh" : tactic => `(tactic| first
  | (exfalso; omega)
  | (shp []; done)
  | (have ht0 : t < 32 := by omega
     by_cases h0 : t = 0
     · subst h0; shp []; done
     · first | (exfalso; omega) | (shp [h0, ht0]; done))
  | (have ht1 : 32 ≤ t := by omega
     have ht' : ¬t < 32 := by omega
     by_cases h32 : t = 32
     · subst h32; shp []; done
     · first | (exfalso; omega) | (shp [h32, ht', ht1]; done)))

set_option maxHeartbeats 8000000 in
/-- **A run's records**, stopped anywhere (the annotation at any line), are of the thread's shape: each event
of its position's, each record with a unit a multiply, a commit or a `tcgen05.ld`. -/
theorem shape {env : Env Reg Loc} {t k : Nat} {s : TState Reg} {rs : List (StepOut Loc)} (hA : ann env t k s rs) :
    Shaped env t 0 rs := by
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
  all_goals simp only [ann] at hA
  all_goals try casesm* _ ∧ _, ∃ _, _, _ ∨ _
  all_goals try subst rs
  all_goals first
    | (shp []; done)
    | (exfalso; omega)
    | contradiction
    | exact (A4.shaped ‹_› (by omega)).1
    | exact (F14.shaped ‹_›).1
    | exact (B15.shaped ‹_›).1
    | exact (L19.shaped ‹_› (by omega)).1
    | exact (S27.shaped ‹_› (by omega)).1
    | exact (D29.shaped ‹_› (by omega)).1
    | exact (W42.shaped ‹_› (by omega)).1
    | exact (Q42.shaped ‹_› (by omega)).1
    | (have hsh := A4.shaped ‹_› (by omega); refine hsh.1.append ?_; rw [hsh.2]; ext_sh)
    | (have hsh := F14.shaped ‹_›; refine hsh.1.append ?_; rw [hsh.2]
       by_cases ht32 : t < 32
       · simp only [ht32, ↓reduceIte]; ext_sh
       · simp only [ht32, ↓reduceIte]; ext_sh)
    | (have hsh := B15.shaped ‹_›; refine hsh.1.append ?_; rw [hsh.2]
       by_cases ht32 : t < 32
       · simp only [ht32, ↓reduceIte]; ext_sh
       · simp only [ht32, ↓reduceIte]; ext_sh)
    | (have hsh := L19.shaped ‹_› (by omega); refine hsh.1.append ?_; rw [hsh.2]; ext_sh)
    | (have hsh := S27.shaped ‹_› (by omega); refine hsh.1.append ?_; rw [hsh.2]; ext_sh)
    | (have hsh := D29.shaped ‹_› (by omega); refine hsh.1.append ?_; rw [hsh.2]; ext_sh)
    | (have hsh := W42.shaped ‹_› (by omega); refine hsh.1.append ?_; rw [hsh.2]; ext_sh)
    | (have hsh := Q42.shaped ‹_› (by omega); refine hsh.1.append ?_; rw [hsh.2]; ext_sh)
    | ext_sh

/-! ## A run's records, up to its length -/

/-- **A warp-0 lane's records up to `N`**: each milestone of the annotation a run of `N` records has passed heads its
records (a meeting is passed where a record follows it, a failed meeting being a run's last record): the allocation
(`A4`, or its failed meeting, the run's last), the records before the first `bar.sync 0` (`F14`), through the address's load (`B15`), through `tcgen05.ld` (or its failed
meeting, the run's last), through the output store, through its before-fence (`S27`), through the second `bar.sync 0`
and its after-fence, through the free (or its failed meeting, the run's last). -/
structure Upto0 (env : Env Reg Loc) (t N : Nat) (rs : List (StepOut Loc)) : Prop where
  a4 : 4 ≤ N → (∃ rs0, A4 env t rs0 ∧ rs0 <+: rs) ∨ ∃ i, rs = [e, e, e, met1 env 0 3 (Nat.pair 32 1160) i]
  f14 : 12 + o0 t ≤ N → ∃ rs0, F14 env t rs0 ∧ rs0 <+: rs
  b15 : 14 + o0 t ≤ N → ∃ a rs0, B15 env t a rs0 ∧ rs0 <+: rs
  l19 : 18 + o0 t ≤ N → (∃ a m rs0, L19 env t a m rs0 ∧ rs0 <+: rs) ∨
    ∃ a rs0 v w i ls x m, B15 env t a rs0 ∧ rs = rs0 ++ [e, wt v w, fn .tcAfter, tldBad env (a % 2 ^ 32) i ls x m]
  out : 24 + o0 t ≤ N → ∃ a m rs0 i u0 w0 vp np ls, L19 env t a m rs0 ∧ Loaded 8 vp np ∧
    env.bytes (.sp .global) 4 4 ((np + t * 4) % 2 ^ 64) = some ls ∧
    rs0 ++ [twt env i u0 w0, ld p8 vp, e, e, e, st ls (m % 2 ^ 32)] <+: rs
  s27 : 25 + o0 t ≤ N → ∃ a rs0, S27 env t a rs0 ∧ rs0 <+: rs
  b27 : 27 + o0 t ≤ N → ∃ a rs0 i u0 w0 u w, S27 env t a rs0 ∧
    rs0 ++ [barRec env 4 26 i u0 w0 u w, fn .tcAfter] <+: rs
  free : 28 + o0 t ≤ N → (∃ a rs0, D29 env t a rs0 ∧ rs0 <+: rs) ∨
    ∃ a rs0 i u0 w0 u w i', S27 env t a rs0 ∧
      rs = rs0 ++ [barRec env 4 26 i u0 w0 u w, fn .tcAfter, met1 env 5 28 (Nat.pair 32 a) i']

/-- **A warp-1 thread's records up to `N`**: through the address's load (`B15`), thread 32's through its multiply,
through the commit (`W42`), through the second `bar.sync 0` (`Q42`, passed). -/
structure Upto1 (env : Env Reg Loc) (t N : Nat) (rs : List (StepOut Loc)) : Prop where
  b15 : 5 ≤ N → ∃ a rs0, B15 env t a rs0 ∧ rs0 <+: rs
  mma : t = 32 → 16 ≤ N → ∃ a rs0 rd ds vs ws, B15 env t a rs0 ∧ MmaOk env a rd ds vs ws ∧
    rs0 ++ [e, e, e, fn .tcAfter, e, e, e, e, e, e, mmaR a rd ds vs ws] <+: rs
  w42 : 8 + o32 t ≤ N → ∃ rs0, W42 env t rs0 ∧ rs0 <+: rs
  q42 : 10 + o32 t ≤ N → ∃ rs0, Q42 env t rs0 ∧ rs0 <+: rs

/-- Fewer records pass fewer milestones. -/
theorem Upto0.down {env : Env Reg Loc} {t N M : Nat} {rs : List (StepOut Loc)} (h : Upto0 env t N rs)
    (hle : ∀ g ∈ [4, 12 + o0 t, 14 + o0 t, 18 + o0 t, 24 + o0 t, 25 + o0 t, 27 + o0 t, 28 + o0 t], g ≤ M → g ≤ N) :
    Upto0 env t M rs :=
  ⟨fun hg => h.a4 (hle _ (by simp) hg), fun hg => h.f14 (hle _ (by simp) hg), fun hg => h.b15 (hle _ (by simp) hg), fun hg => h.l19 (hle _ (by simp) hg),
    fun hg => h.out (hle _ (by simp) hg), fun hg => h.s27 (hle _ (by simp) hg), fun hg => h.b27 (hle _ (by simp) hg), fun hg => h.free (hle _ (by simp) hg)⟩

theorem Upto1.down {env : Env Reg Loc} {t N M : Nat} {rs : List (StepOut Loc)} (h : Upto1 env t N rs)
    (hle : ∀ g ∈ [5, 16, 8 + o32 t, 10 + o32 t], g ≤ M → g ≤ N) : Upto1 env t M rs :=
  ⟨fun hg => h.b15 (hle _ (by simp) hg), fun h32 hg => h.mma h32 (hle _ (by simp) hg),
    fun hg => h.w42 (hle _ (by simp) hg), fun hg => h.q42 (hle _ (by simp) hg)⟩

theorem A4.upto {env : Env Reg Loc} {t : Nat} {rs0 rs : List (StepOut Loc)} (h : A4 env t rs0) (hp : rs0 <+: rs) :
    Upto0 env t (11 + o0 t) rs :=
  ⟨fun _ => .inl ⟨rs0, h, hp⟩, fun h' => by omega, fun h' => by omega, fun h' => by omega, fun h' => by omega,
    fun h' => by omega, fun h' => by omega, fun h' => by omega⟩

theorem F14.upto {env : Env Reg Loc} {t : Nat} {rs0 rs : List (StepOut Loc)} (h : F14 env t rs0) (hp : rs0 <+: rs)
    (ht : t < 32) : Upto0 env t (13 + o0 t) rs := by
  have h' := h
  unfold F14 at h'
  simp only [ht, ↓reduceIte] at h'
  obtain ⟨rs1, q, n, hA4, -, rfl⟩ := h'
  have hU := A4.upto hA4 (((List.prefix_append _ _).trans (List.prefix_append _ _)).trans hp)
  exact ⟨fun h' => hU.a4 (by omega), fun _ => ⟨_, h, hp⟩, fun h' => by omega, fun h' => by omega, fun h' => by omega, fun h' => by omega,
    fun h' => by omega, fun h' => by omega⟩

theorem B15.upto {env : Env Reg Loc} {t a : Nat} {rs0 rs : List (StepOut Loc)} (h : B15 env t a rs0) (hp : rs0 <+: rs)
    (ht : t < 32) : Upto0 env t (17 + o0 t) rs := by
  obtain ⟨rs1, i, u0, w0, u, w, va, hF, hva, rfl⟩ := h
  have hU := F14.upto hF ((List.prefix_append _ _).trans hp) ht
  exact ⟨fun h' => hU.a4 (by omega), fun h' => hU.f14 (by omega), fun _ => ⟨a, _, ⟨rs1, i, u0, w0, u, w, va, hF, hva, rfl⟩, hp⟩,
    fun h' => by omega, fun h' => by omega, fun h' => by omega, fun h' => by omega, fun h' => by omega⟩

theorem L19.upto {env : Env Reg Loc} {t a m : Nat} {rs0 rs : List (StepOut Loc)} (h : L19 env t a m rs0) (hp : rs0 <+: rs)
    (ht : t < 32) : Upto0 env t (23 + o0 t) rs := by
  have h' := h
  obtain ⟨rs1, v, w, i, u0, w0, ls, x, hB, -, -, rfl⟩ := h'
  have hU := B15.upto hB ((List.prefix_append _ _).trans hp) ht
  exact ⟨fun h' => hU.a4 (by omega), fun h' => hU.f14 (by omega), fun h' => hU.b15 (by omega), fun _ => .inl ⟨a, m, _, h, hp⟩,
    fun h' => by omega, fun h' => by omega, fun h' => by omega, fun h' => by omega⟩

/-- Past the output store. -/
theorem L19.upto_st {env : Env Reg Loc} {t a m : Nat} {rs0 rs : List (StepOut Loc)} {i : Offers} {u0 w0 vp : Val} {np : Nat}
    {ls : List Loc} (h : L19 env t a m rs0) (hvp : Loaded 8 vp np)
    (hls : env.bytes (.sp .global) 4 4 ((np + t * 4) % 2 ^ 64) = some ls)
    (hp : rs0 ++ [twt env i u0 w0, ld p8 vp, e, e, e, st ls (m % 2 ^ 32)] <+: rs) (ht : t < 32) :
    Upto0 env t (24 + o0 t) rs := by
  have hU := L19.upto h ((List.prefix_append _ _).trans hp) ht
  exact ⟨fun h' => hU.a4 (by omega), fun h' => hU.f14 (by omega), fun h' => hU.b15 (by omega), fun h' => hU.l19 (by omega),
    fun _ => ⟨a, m, rs0, i, u0, w0, vp, np, ls, h, hvp, hls, hp⟩, fun h' => by omega, fun h' => by omega,
    fun h' => by omega⟩

theorem S27.upto {env : Env Reg Loc} {t a : Nat} {rs0 rs : List (StepOut Loc)} (h : S27 env t a rs0) (hp : rs0 <+: rs)
    (ht : t < 32) : Upto0 env t (26 + o0 t) rs := by
  have h' := h
  obtain ⟨rs1, m, i, u0, w0, vp, np, ls, hL, hvp, hls, rfl⟩ := h'
  have hp' : rs1 ++ [twt env i u0 w0, ld p8 vp, e, e, e, st ls (m % 2 ^ 32)] <+: rs :=
    (List.prefix_append _ [fn .tcBefore]).trans
      (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hp)
  have hU := L19.upto_st hL hvp hls hp' ht
  exact ⟨fun h' => hU.a4 (by omega), fun h' => hU.f14 (by omega), fun h' => hU.b15 (by omega), fun h' => hU.l19 (by omega),
    fun h' => hU.out (by omega), fun _ => ⟨a, _, h, hp⟩, fun h' => by omega, fun h' => by omega⟩

/-- Past the second `bar.sync 0`: its record and the after-fence. -/
theorem S27.upto_bar {env : Env Reg Loc} {t a : Nat} {rs0 rs : List (StepOut Loc)} {i : Offers} {u0 w0 u w : Val}
    (h : S27 env t a rs0) (hp : rs0 ++ [barRec env 4 26 i u0 w0 u w, fn .tcAfter] <+: rs) (ht : t < 32) :
    Upto0 env t (27 + o0 t) rs := by
  have hU := S27.upto h ((List.prefix_append _ _).trans hp) ht
  exact ⟨fun h' => hU.a4 (by omega), fun h' => hU.f14 (by omega), fun h' => hU.b15 (by omega), fun h' => hU.l19 (by omega),
    fun h' => hU.out (by omega), fun h' => hU.s27 (by omega), fun _ => ⟨a, rs0, i, u0, w0, u, w, h, hp⟩,
    fun h' => by omega⟩

theorem D29.upto {env : Env Reg Loc} {t a : Nat} {rs0 rs : List (StepOut Loc)} (h : D29 env t a rs0) (hp : rs0 <+: rs)
    (ht : t < 32) : Upto0 env t (28 + o0 t) rs := by
  have h' := h
  obtain ⟨rs1, i, u0, w0, u, w, i', u0', w0', v, u', cs, hS, -, rfl⟩ := h'
  have hU := S27.upto_bar hS
    ((List.prefix_append _ [dealloc env t i' u0' w0' a cs v u']).trans
      (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hp)) ht
  exact ⟨fun h' => hU.a4 (by omega), fun h' => hU.f14 (by omega), fun h' => hU.b15 (by omega), fun h' => hU.l19 (by omega),
    fun h' => hU.out (by omega), fun h' => hU.s27 (by omega), fun h' => hU.b27 (by omega), fun _ => .inl ⟨a, _, h, hp⟩⟩

theorem B15.upto1 {env : Env Reg Loc} {t a : Nat} {rs0 rs : List (StepOut Loc)} (h : B15 env t a rs0) (hp : rs0 <+: rs)
    (ht : 32 ≤ t) : Upto1 env t 7 rs :=
  ⟨fun _ => ⟨a, rs0, h, hp⟩, fun h32 h' => by omega, fun h' => by unfold o32 at h'; split_ifs at h' <;> omega,
    fun h' => by unfold o32 at h'; split_ifs at h' <;> omega⟩

theorem B15.upto_mma {env : Env Reg Loc} {a : Nat} {rs0 rs : List (StepOut Loc)} {rd : List (List Loc × AsyncOperand)}
    {ds : List Loc} {vs : List Val} {ws : List Nat} (h : B15 env 32 a rs0) (hok : MmaOk env a rd ds vs ws)
    (hp : rs0 ++ [e, e, e, fn .tcAfter, e, e, e, e, e, e, mmaR a rd ds vs ws] <+: rs) : Upto1 env 32 16 rs := by
  have hU := B15.upto1 h ((List.prefix_append _ _).trans hp) (by norm_num)
  exact ⟨fun h' => hU.b15 (by omega), fun _ _ => ⟨a, rs0, rd, ds, vs, ws, h, hok, hp⟩, fun h' => by simp [o32] at h',
    fun h' => by simp [o32] at h'⟩

theorem W42.upto {env : Env Reg Loc} {t : Nat} {rs0 rs : List (StepOut Loc)} (h : W42 env t rs0) (hp : rs0 <+: rs)
    (ht : 32 ≤ t) : Upto1 env t (9 + o32 t) rs := by
  have h' := h
  obtain ⟨a, rs1, hB, hW⟩ := h'
  by_cases h32 : t = 32
  · subst h32
    rw [if_pos rfl] at hW
    obtain ⟨rd, ds, vs, ws, w, hok, rfl⟩ := hW
    have hU := B15.upto_mma hB hok ((List.prefix_append _ [commit w]).trans
      (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hp))
    exact ⟨fun h' => hU.b15 (by omega), fun h32 h' => hU.mma h32 (by omega), fun _ => ⟨_, h, hp⟩,
      fun h' => by simp [o32] at h'⟩
  · rw [if_neg h32] at hW
    subst hW
    have hU := B15.upto1 hB ((List.prefix_append _ _).trans hp) ht
    exact ⟨fun h' => hU.b15 (by omega), fun h' => absurd h' h32, fun _ => ⟨_, h, hp⟩, fun h' => by omega⟩

theorem Q42.upto {env : Env Reg Loc} {t : Nat} {rs0 rs : List (StepOut Loc)} (h : Q42 env t rs0) (hp : rs0 <+: rs)
    (ht : 32 ≤ t) : Upto1 env t (10 + o32 t) rs := by
  have h' := h
  obtain ⟨rs1, i, u0, w0, u, w, hW, rfl⟩ := h'
  have hU := W42.upto hW ((List.prefix_append _ _).trans hp) ht
  exact ⟨fun h' => hU.b15 (by omega), fun h32 h' => hU.mma h32 (by subst h32; simp [o32]),
    fun h' => hU.w42 (by omega), fun _ => ⟨_, h, hp⟩⟩

/-- A run stopped at a failed `tcgen05.ld` meeting. -/
theorem B15.upto_ld_bad {env : Env Reg Loc} {t a : Nat} {rs0 : List (StepOut Loc)} {v w : Val} {i : Offers} {ls : List Loc}
    {x : Val} {m : Nat} (h : B15 env t a rs0) (ht : t < 32) :
    Upto0 env t (18 + o0 t) (rs0 ++ [e, wt v w, fn .tcAfter, tldBad env (a % 2 ^ 32) i ls x m]) := by
  have hU := B15.upto h (List.prefix_append rs0 [e, wt v w, fn .tcAfter, tldBad env (a % 2 ^ 32) i ls x m]) ht
  exact ⟨fun h' => hU.a4 (by omega), fun h' => hU.f14 (by omega), fun h' => hU.b15 (by omega), fun _ => .inr ⟨a, rs0, v, w, i, ls, x, m, h, rfl⟩,
    fun h' => by omega, fun h' => by omega, fun h' => by omega, fun h' => by omega⟩

/-- A run stopped at a failed meeting of the free. -/
theorem S27.upto_free_bad {env : Env Reg Loc} {t a : Nat} {rs0 : List (StepOut Loc)} {i : Offers} {u0 w0 u w : Val}
    {i' : Offers} (h : S27 env t a rs0) (ht : t < 32) :
    Upto0 env t (28 + o0 t) (rs0 ++ [barRec env 4 26 i u0 w0 u w, fn .tcAfter, met1 env 5 28 (Nat.pair 32 a) i']) := by
  have hU := S27.upto_bar (i := i) (u0 := u0) (w0 := w0) (u := u) (w := w)
    (rs := rs0 ++ [barRec env 4 26 i u0 w0 u w, fn .tcAfter, met1 env 5 28 (Nat.pair 32 a) i']) h
    ⟨[met1 env 5 28 (Nat.pair 32 a) i'], by simp⟩ ht
  exact ⟨fun h' => hU.a4 (by omega), fun h' => hU.f14 (by omega), fun h' => hU.b15 (by omega), fun h' => hU.l19 (by omega),
    fun h' => hU.out (by omega), fun h' => hU.s27 (by omega), fun h' => hU.b27 (by omega),
    fun _ => .inr ⟨a, rs0, i, u0, w0, u, w, i', h, rfl⟩⟩

/-- A run stopped at the allocation's failed meeting. -/
theorem Upto0.met4 {env : Env Reg Loc} {t : Nat} {i : Offers} : Upto0 env t 4 [e, e, e, met1 env 0 3 (Nat.pair 32 1160) i] :=
  ⟨fun _ => .inr ⟨i, rfl⟩, fun h => by unfold o0 at h; split_ifs at h <;> omega,
    fun h => by unfold o0 at h; split_ifs at h <;> omega, fun h => by unfold o0 at h; split_ifs at h <;> omega,
    fun h => by unfold o0 at h; split_ifs at h <;> omega, fun h => by unfold o0 at h; split_ifs at h <;> omega,
    fun h => by unfold o0 at h; split_ifs at h <;> omega, fun h => by unfold o0 at h; split_ifs at h <;> omega⟩

/-- Records short of the first milestone. -/
theorem Upto0.none {env : Env Reg Loc} {t N : Nat} {rs : List (StepOut Loc)} (h : N < 4) : Upto0 env t N rs :=
  ⟨fun hg => by omega, fun hg => by omega, fun hg => by omega, fun hg => by omega, fun hg => by omega, fun hg => by omega,
    fun hg => by omega, fun hg => by omega⟩

theorem Upto1.none {env : Env Reg Loc} {t N : Nat} {rs : List (StepOut Loc)} (h : N < 5) : Upto1 env t N rs :=
  ⟨fun hg => by omega, fun _ hg => by omega, fun hg => by unfold o32 at hg; split_ifs at hg <;> omega,
    fun hg => by unfold o32 at hg; split_ifs at hg <;> omega⟩

/-- The lengths of the records past a milestone and the milestones' bounds, compared. -/
macro "lens" : tactic => `(tactic| (
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  try simp only [List.length_append, List.length_cons, List.length_nil] at *
  try unfold o0 at *
  try unfold o32 at *
  (try split_ifs at *) <;> omega))

set_option maxHeartbeats 8000000 in
/-- **A warp-0 lane's records up to its run's length** (`Upto0`), the run stopped anywhere. -/
theorem upto0 {env : Env Reg Loc} {t k : Nat} {s : TState Reg} {rs : List (StepOut Loc)} (hA : ann env t k s rs)
    (ht : t < 32) :
    Upto0 env t rs.length rs := by
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
  all_goals simp only [ann] at hA
  all_goals try casesm* _ ∧ _, ∃ _, _, _ ∨ _
  all_goals try subst rs
  all_goals first
    | (exfalso; omega)
    | contradiction
    | exact Upto0.none (by simp only [List.length_cons, List.length_nil]; omega)
    | exact Upto0.met4
    | exact (D29.upto ‹_› (List.prefix_append _ _) ht).down (by have := (D29.shaped ‹_› ht).2; lens)
    | exact (D29.upto ‹_› (List.prefix_refl _) ht).down (by have := (D29.shaped ‹_› ht).2; lens)
    | exact (S27.upto_bar ‹_› (List.prefix_refl _) ht).down (by have := (S27.shaped ‹_› ht).2; lens)
    | exact (S27.upto_free_bad ‹_› ht).down (by have := (S27.shaped ‹_› ht).2; lens)
    | exact (S27.upto ‹_› (List.prefix_append _ _) ht).down (by have := (S27.shaped ‹_› ht).2; lens)
    | exact (S27.upto ‹_› (List.prefix_refl _) ht).down (by have := (S27.shaped ‹_› ht).2; lens)
    | exact (L19.upto_st ‹_› ‹_› ‹_› (List.prefix_refl _) ht).down (by have := (L19.shaped ‹_› ht).2; lens)
    | exact (L19.upto ‹_› (List.prefix_append _ _) ht).down (by have := (L19.shaped ‹_› ht).2; lens)
    | exact (L19.upto ‹_› (List.prefix_refl _) ht).down (by have := (L19.shaped ‹_› ht).2; lens)
    | exact (B15.upto_ld_bad ‹_› ht).down (by have := (B15.shaped ‹_›).2; lens)
    | exact (B15.upto ‹_› (List.prefix_append _ _) ht).down (by have := (B15.shaped ‹_›).2; lens)
    | exact (B15.upto ‹_› (List.prefix_refl _) ht).down (by have := (B15.shaped ‹_›).2; lens)
    | exact (F14.upto ‹_› (List.prefix_append _ _) ht).down (by have := (F14.shaped ‹_›).2; lens)
    | exact (F14.upto ‹_› (List.prefix_refl _) ht).down (by have := (F14.shaped ‹_›).2; lens)
    | exact (A4.upto ‹_› (List.prefix_append _ _)).down (by have := (A4.shaped ‹_› ht).2; lens)
    | exact (A4.upto ‹_› (List.prefix_refl _)).down (by have := (A4.shaped ‹_› ht).2; lens)

set_option maxHeartbeats 8000000 in
/-- **A warp-1 thread's records up to its run's length** (`Upto1`), the run stopped anywhere. -/
theorem upto1 {env : Env Reg Loc} {t k : Nat} {s : TState Reg} {rs : List (StepOut Loc)} (hA : ann env t k s rs)
    (ht : 32 ≤ t) :
    Upto1 env t rs.length rs := by
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
  all_goals simp only [ann] at hA
  all_goals try casesm* _ ∧ _, ∃ _, _, _ ∨ _
  all_goals try subst rs
  all_goals first
    | (exfalso; omega)
    | contradiction
    | exact Upto1.none (by simp only [List.length_cons, List.length_nil]; omega)
    | exact Upto1.none (by have := (F14.shaped ‹_›).2; simp only [show ¬t < 32 by omega, ↓reduceIte,
        List.length_append, List.length_cons, List.length_nil] at *; omega)
    | exact (Q42.upto ‹_› (List.prefix_append _ _) ht).down (by have := (Q42.shaped ‹_› ht).2; lens)
    | exact (Q42.upto ‹_› (List.prefix_refl _) ht).down (by have := (Q42.shaped ‹_› ht).2; lens)
    | exact (W42.upto ‹_› (List.prefix_append _ _) ht).down (by have := (W42.shaped ‹_› ht).2; lens)
    | exact (W42.upto ‹_› (List.prefix_refl _) ht).down (by have := (W42.shaped ‹_› ht).2; lens)
    | (obtain rfl : t = 32 := ‹_›
       exact (B15.upto_mma ‹_› ‹_› (List.prefix_refl _)).down (by have := (B15.shaped ‹_›).2; lens))
    | exact (B15.upto1 ‹_› (List.prefix_append _ _) ht).down (by have := (B15.shaped ‹_›).2; lens)
    | exact (B15.upto1 ‹_› (List.prefix_refl _) ht).down (by have := (B15.shaped ‹_›).2; lens)

/-- A thread's record of its `bar.sync 0` of index `m` (0 or 1): warp 0's after its block's store, proxy fence and
(lane 0) init, then after its before-fence; warp 1's fourth, then after (thread 32) its multiply and commit. -/
def bp (m t : Nat) : Nat := if t < 32 then (if m = 0 then 12 else 25) + o0 t else if m = 0 then 3 else 8 + o32 t

/-- An event of records a prefix of the run places after its first records. -/
theorem pos_of {L : Type} {rs0 rs1 rs : List (StepOut L)} (hp : rs0 ++ rs1 <+: rs) {i k j : Nat} {x : Ev L}
    (hx : (i, k, j, x) ∈ posFrom rs0.length rs1) : (i, k, j, x) ∈ positions rs :=
  (positions_prefix hp (by rw [positions, posFrom_append, Nat.zero_add]; exact List.mem_append_right _ hx)).1

/-- A record of a prefix is the run's. -/
theorem prefix_get {α : Type} {l₁ l₂ : List α} (h : l₁ <+: l₂) {i : Nat} (hi : i < l₁.length) : l₂[i]? = l₁[i]? := by
  obtain ⟨_, rfl⟩ := h
  exact List.getElem?_append_left hi

/-- **A run that passes a `bar.sync 0`** (a record follows its record `bp m t`) arrives at the barrier's word there,
reading `u`, and waits for `u`'s phase to complete. -/
theorem bar_rounds {env : Env Reg Loc} {t k : Nat} {s : TState Reg} {rs : List (StepOut Loc)} (hA : ann env t k s rs)
    {m : Nat}
    (hm : m < 2) (hl : bp m t + 2 ≤ rs.length) :
    ∃ u w, (bp m t, 2, 0, Ev.acc ⟨[env.bar 0], .rmw (.strong (.relaxed, .release) .cta)
        (.bar (0, none) 0 env.ctaSize (weight env)) none u⟩) ∈ positions rs ∧
      (bp m t, 3, 0, Ev.acc ⟨[env.bar 0], .read (.strong .acquire .cta) (.wait (.past u.phase)) w⟩) ∈ positions rs := by
  have key : ∀ {rs0 rest : List (StepOut Loc)} {c c' : Nat} {i : Offers} {u0 w0 u w : Val},
      rs0 ++ barRec env c c' i u0 w0 u w :: rest <+: rs → rs0.length = bp m t →
      ∃ u w, (bp m t, 2, 0, Ev.acc ⟨[env.bar 0], .rmw (.strong (.relaxed, .release) .cta)
        (.bar (0, none) 0 env.ctaSize (weight env)) none u⟩) ∈ positions rs ∧
      (bp m t, 3, 0, Ev.acc ⟨[env.bar 0], .read (.strong .acquire .cta) (.wait (.past u.phase)) w⟩) ∈ positions rs := by
    intro rs0 rest c c' i u0 w0 u w hp hlen
    refine ⟨u, w, ?_, ?_⟩ <;> rw [← hlen] <;> exact pos_of hp (by simp [posFrom, barRec])
  by_cases ht : t < 32
  · have hU := upto0 hA ht
    obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
    · obtain ⟨a, rs0, ⟨rs1, i, u0, w0, u, w, va, hF, -, rfl⟩, hp⟩ :=
        hU.b15 (by simp [bp, ht] at hl; omega)
      exact key hp (by simp [hF.shaped.2, ht, bp])
    · obtain ⟨a, rs0, i, u0, w0, u, w, hS, hp⟩ := hU.b27 (by simp [bp, ht] at hl; omega)
      exact key hp (by simp [(hS.shaped ht).2, ht, bp])
  · have hU := upto1 hA (by omega)
    obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
    · obtain ⟨a, rs0, ⟨rs1, i, u0, w0, u, w, va, hF, -, rfl⟩, hp⟩ :=
        hU.b15 (by simp [bp, ht] at hl; omega)
      exact key hp (by simp [hF.shaped.2, ht, bp])
    · obtain ⟨rs0, ⟨rs1, i, u0, w0, u, w, hW, rfl⟩, hp⟩ := hU.q42 (by simp [bp, ht] at hl; omega)
      exact key (rest := []) hp (by simp [(hW.shaped (by omega)).2, ht, bp])

/-- **A run's fences and its load's completion, where it passed them**: thread 32's after-fence (record 8); a warp-0
lane's `tcgen05.wait::ld` completion (record `18 + o0 t`) and before-fence (`24 + o0 t`), its after-fence
(`26 + o0 t`). -/
theorem run_has {env : Env Reg Loc} {t k : Nat} {s : TState Reg} {rs : List (StepOut Loc)} (hA : ann env t k s rs) :
    (t = 32 → 16 ≤ rs.length → (8, 0, 0, Ev.fence .tcAfter) ∈ positions rs) ∧
    (t < 32 → 25 + o0 t ≤ rs.length → (18 + o0 t, 2, 0, Ev.asyncWait (.tc false)) ∈ positions rs ∧
      (24 + o0 t, 0, 0, Ev.fence .tcBefore) ∈ positions rs) ∧
    (t < 32 → 27 + o0 t ≤ rs.length → (26 + o0 t, 0, 0, Ev.fence .tcAfter) ∈ positions rs) := by
  refine ⟨fun h32 hl => ?_, fun ht hl => ?_, fun ht hl => ?_⟩
  · subst h32
    obtain ⟨a, rs0, rd, ds, vs, ws, hB, -, hp⟩ := (upto1 hA (by norm_num)).mma rfl hl
    have h6 := hB.shaped.2
    simp only [show ¬(32 : Nat) < 32 by norm_num, ↓reduceIte] at h6
    exact pos_of hp (by rw [h6]; simp [posFrom, e, fn, mmaR])
  · obtain ⟨a, rs0, hS, hp⟩ := (upto0 hA ht).s27 hl
    obtain ⟨rs1, m, i, u0, w0, vp, np, ls, hL, -, -, rfl⟩ := hS
    have h19 := (hL.shaped ht).2
    constructor <;> refine pos_of hp ?_ <;> rw [h19] <;> by_cases h0 : t = 0 <;>
      simp [posFrom, twt, sync, ld, e, st, fn, o0, h0]
  · obtain ⟨a, rs0, i, u0, w0, u, w, hS, hp⟩ := (upto0 hA ht).b27 hl
    refine pos_of hp ?_
    rw [(hS.shaped ht).2]
    by_cases h0 : t = 0 <;> simp [posFrom, barRec, fn, o0, h0]

/-- **A complete run's length**: a warp-0 lane's 29 records (lane 0's 30), a warp-1 thread's 10 (thread 32's 19). -/
theorem full_len {env : Env Reg Loc} {t : Nat} {rs : List (StepOut Loc)} (hF : Full env t rs) :
    rs.length = if t < 32 then 29 + o0 t else 10 + o32 t := by
  obtain ⟨s, -, ⟨ht, a, rs0, hD, rfl⟩ | ⟨ht, rs0, hQ, rfl⟩⟩ := hF
  · simp only [List.length_append, List.length_cons, List.length_nil, (hD.shaped ht).2, ht, ↓reduceIte]
    omega
  · simp only [List.length_append, List.length_cons, List.length_nil, (hQ.shaped ht).2, show ¬t < 32 by omega,
      ↓reduceIte]
    omega

/-- The descriptor's fields: start 1024, no offsets, no swizzling. -/
theorem desc_of : Desc.of desc = some ⟨1024, 0, 0, 0, 0⟩ := by simp [Desc.of, desc, bits]

/-- The descriptor's element addresses: within the block's 128 bytes from 1024, for either major-ness. -/
theorem desc_addr (tr : Bool) (r k j : Nat) (hj : j < 2) :
    1024 ≤ (⟨1024, 0, 0, 0, 0⟩ : Desc).address tr 2 r k + j ∧ (⟨1024, 0, 0, 0, 0⟩ : Desc).address tr 2 r k + j < 1152 := by
  cases tr <;> simp [Desc.address] <;> omega

/-- The block's 128 bytes as the decode places them, each at `1024 + j`. -/
theorem decoded_byte : (decodeKernelText text).toOption.map (fun d =>
    (List.range 128).all fun j => d.V.locateIn ⟨(1, 1, 1), (1, 1, 1)⟩ 0 0 (.sp .shared) 1 (1024 + j) == some (tileB j)) = some true := by
  native_decide

/-- A one-CTA operation's `mapM` over the CTAs it spans (`Env.sides`' `[.own]`) is its own side's. -/
theorem mapM_own {L β : Type} (f : Side L → Option β) : [Side.own].mapM f = (f .own).map ([·]) := by
  cases h : f .own <;> simp [h]

section Launch

variable {d : KDecoded} (hd : decodeKernelText text = .ok d) {fill : Nat} {out : Alloc}
include hd

/-- The block's byte at shared address `ad` from 1024 to 1151 is its byte `ad - 1024`, for any thread. -/
theorem tile_loc {t ad : Nat} {l : Loc} (h1 : 1024 ≤ ad) (h2 : ad < 1152)
    (hl : ((launch fill out).env d 0 t).locate (.sp .shared) 1 ad = some l) : l = tileB (ad - 1024) := by
  have hb := decoded_byte
  rw [hd] at hb
  simp only [Except.toOption, Option.map_some, Option.some.injEq, List.all_eq_true, List.mem_range, beq_iff_eq] at hb
  have he := decoded_ext
  rw [hd] at he
  have hv : ∀ n, d.vars n = d.V := KDecoded.vars_none (by simpa only [Except.toOption, Option.map_some,
    Option.some.injEq] using he)
  have hs : ∀ (K : Clusters) al n, d.V.locateIn K 0 t (.sp .shared) al n = d.V.locateIn ⟨(1, 1, 1), (1, 1, 1)⟩ 0 0 (.sp .shared) al n := fun K al n => by
    simp only [Vars.locateIn, Clusters.rank_zero, Vars.locate_shared_tid d.V _ t 0]
  have h4 := hb (ad - 1024) (by omega)
  rw [show 1024 + (ad - 1024) = ad by omega] at h4
  simp only [KLaunch.env, Front.threadEnv, KLaunch.locate, hv, hs] at hl
  rw [h4] at hl
  exact (Option.some.inj hl).symm

/-- **The multiply's reads, byte by byte**: A's then B's, row (column) `r`'s element `k`'s byte `j` at index
`32·r + 2·k + j`, the block's byte `16·(r mod 8) + 2·k mod 16 + j` (the descriptor's start 1024, no offsets, K-major). -/
theorem mma_reads_at {t a : Nat} {rd : List (List Loc × AsyncOperand)}
    (h : ((launch fill out).env d 0 t).mmaReads (xOf a) = some rd) :
    ∃ as bs, rd = [(as, .src), (bs, .src)] ∧ as.length = 32 * 128 ∧ bs.length = 32 * 8 ∧
      ∀ r k j, k < 16 → j < 2 → (r < 128 → as[32 * r + (2 * k + j)]? = some (tileB (16 * (r % 8) + 2 * k % 16 + j))) ∧
        (r < 8 → bs[32 * r + (2 * k + j)]? = some (tileB (16 * (r % 8) + 2 * k % 16 + j))) := by
  have hb2 : (xOf a).kind.bytes = 2 := by simp [xOf, MmaKind.bytes, MmaKind.bits]
  have hk16 : (xOf a).kind.k = 16 := by simp [xOf, MmaKind.k, MmaKind.bits]
  have hsh : ∀ (m : Nat) (ls : List Loc),
      ((List.range m).flatMap (fun r => (List.range (xOf a).kind.k).flatMap fun k => (List.range (xOf a).kind.bytes).map
        fun j => ((launch fill out).env d 0 t).window + (⟨1024, 0, 0, 0, 0⟩ : Desc).address false (xOf a).kind.bytes r k + j)).mapM
          (((launch fill out).env d 0 t).locate (.sp .shared) 1) = some ls →
      ∀ r k j, r < m → k < 16 → j < 2 → ls[32 * r + (2 * k + j)]? = some (tileB (16 * (r % 8) + 2 * k % 16 + j)) := by
    intro m ls hls r k j hr hk hj
    obtain ⟨hlen, hget⟩ := mapM_getElem? hls
    have hw : ((launch fill out).env d 0 t).window = 0 := by simp [KLaunch.env, Front.threadEnv]
    have hxs : ((List.range m).flatMap (fun r' => (List.range (xOf a).kind.k).flatMap fun k' =>
        (List.range (xOf a).kind.bytes).map fun j' => ((launch fill out).env d 0 t).window +
          (⟨1024, 0, 0, 0, 0⟩ : Desc).address false (xOf a).kind.bytes r' k' + j'))[32 * r + (2 * k + j)]? =
        some ((⟨1024, 0, 0, 0, 0⟩ : Desc).address false 2 r k + j) := by
      simp only [hw, hb2, hk16, List.flatMap_def]
      rw [flatten_getElem? (n := 32) (fun z hz => by
        rcases List.mem_map.1 hz with ⟨_, _, rfl⟩; simp [List.length_flatten, Function.comp_def]) (by omega)]
      simp only [List.getElem?_map, List.getElem?_range hr, Option.map_some, Option.bind_some]
      rw [flatten_getElem? (n := 2) (fun z hz => by rcases List.mem_map.1 hz with ⟨_, _, rfl⟩; simp) hj]
      simp only [List.getElem?_map, List.getElem?_range hk, List.getElem?_range hj, Option.map_some, Option.bind_some,
        Nat.zero_add]
    have hi := hget (32 * r + (2 * k + j))
    rw [hxs, Option.bind_some] at hi
    have hlt : 32 * r + (2 * k + j) < ls.length := hlen ▸ (List.getElem?_eq_some_iff.1 hxs).1
    rw [List.getElem?_eq_getElem hlt] at hi ⊢
    obtain ⟨h1, h2⟩ := desc_addr false r k j hj
    rw [tile_loc hd h1 h2 hi]
    simp only [Desc.address, Option.some.injEq, tileB, Loc.byte.injEq, true_and]
    simp
    omega
  have htA : (xOf a).transA = false := by simp [xOf, IDesc.of, idesc, bits]
  have htB : (xOf a).transB = false := by simp [xOf, IDesc.of, idesc, bits]
  simp only [Env.mmaReads, MmaKind.filled (show (xOf a).kind.block = none from rfl), xOf_aTmem, show (xOf a).accumulate = false from rfl, show (xOf a).scales = none from rfl,
    show (xOf a).kind.k * (xOf a).kind.bits / 8 / (xOf a).kind.bytes = (xOf a).kind.k by simp [xOf, MmaKind.k, MmaKind.bits, MmaKind.bytes], List.append_nil, show (xOf a).a = desc from rfl,
    show (xOf a).b = desc from rfl, htA, htB, desc_of, Option.bind_some, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind,
    Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Option.map_eq_some_iff, mapM_own,
    List.length_singleton, Nat.div_one, List.getElem?_cons_zero] at h
  obtain ⟨_, ⟨as, has, rfl⟩, _, ⟨_, ⟨bs, hbs, rfl⟩, rfl⟩, rfl⟩ := h
  refine ⟨as, bs, rfl, ?_, ?_, fun r k j hk hj =>
    ⟨fun hr => hsh _ _ has r k j (by simpa using hr) hk hj, fun hr => hsh _ _ hbs r k j (by simpa using hr) hk hj⟩⟩
  · rw [(mapM_getElem? has).1]
    simp only [List.length_flatMap, List.length_map, List.length_range, List.map_const', List.sum_replicate_nat, xOf_m, hb2, hk16]
  · rw [(mapM_getElem? hbs).1]
    simp only [List.length_flatMap, List.length_map, List.length_range, List.map_const', List.sum_replicate_nat, xOf_n, hb2, hk16]

/-- **The multiply's operand reads** (`Env.mmaReads` of `xOf a`): every byte is one of the block's. -/
theorem mma_reads_tile {t a : Nat} {rd : List (List Loc × AsyncOperand)}
    (h : ((launch fill out).env d 0 t).mmaReads (xOf a) = some rd) : ∀ p ∈ rd, ∀ l ∈ p.1, ∃ j < 128, l = tileB j := by
  obtain ⟨as, bs, rfl, has, hbs, hlay⟩ := mma_reads_at hd h
  have key : ∀ (m : Nat) (ls : List Loc), ls.length = 32 * m → (∀ r k j, r < m → k < 16 → j < 2 →
      ls[32 * r + (2 * k + j)]? = some (tileB (16 * (r % 8) + 2 * k % 16 + j))) → ∀ l ∈ ls, ∃ jb < 128, l = tileB jb := by
    intro m ls hlen hget l hl
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
    have hg := hget (i / 32) (i % 32 / 2) (i % 2) (by omega) (by omega) (by omega)
    rw [show 32 * (i / 32) + (2 * (i % 32 / 2) + i % 2) = i by omega, List.getElem?_eq_getElem hi,
      Option.some.injEq] at hg
    exact ⟨_, by omega, hg⟩
  intro p hp l hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact key 128 as has (fun r k j hr hk hj => (hlay r k j hk hj).1 hr) l hl
  · exact key 8 bs hbs (fun r k j hr hk hj => (hlay r k j hk hj).2 hr) l hl

/-- **A run stopped anywhere**: a thread's run from its start is annotated at its state's line (`th_annot`). -/
theorem th_ann (th : Th fill out) {rs : List (StepOut Loc)} {s : TState Reg}
    (g : Run ((launch fill out).env d th.1 th.2) ((launch fill out).env d th.1 th.2).start rs s) :
    ann ((launch fill out).env d th.1 th.2) th.2 s.pc s rs :=
  ((th_annot hd th).run g).1.2

/-- **A complete run's records**: a thread's run from its start to its exit is `Full`. -/
theorem th_full (th : Th fill out) {rs : List (StepOut Loc)} {s : TState Reg}
    (g : Run ((launch fill out).env d th.1 th.2) ((launch fill out).env d th.1 th.2).start rs s)
    (hxs : Exited ((launch fill out).env d th.1 th.2) s) : Full ((launch fill out).env d th.1 th.2) th.2 rs := by
  obtain ⟨hle, hann⟩ := ((th_annot hd th).run g).1
  have hlen := KLaunch.line_th (Q := fun env _ _ => env.code.length = 44)
    (fun _ _ hk _ _ => by rw [hk.code_is (KDecoded.is_of decoded hd)]; simp [body]) (by norm_num)
    (by norm_num) th
  have h45 : s.pc = 44 := by
    have := List.getElem?_eq_none_iff.1 hxs
    simp only [hlen] at this
    omega
  rw [h45] at hann
  exact ⟨s, hann⟩

/-- **Every run is bounded**: no thread's run from its start has more than 89 records (`Annot.bound`, `μ`). -/
theorem bounded (th : Th fill out) {rs : List (StepOut Loc)} {s : TState Reg}
    (g : Run ((launch fill out).env d th.1 th.2) ((launch fill out).env d th.1 th.2).start rs s) :
    rs.length ≤ 89 := by
  have := (th_annot hd th).bound g
  have h0 := KLaunch.line_th (Q := fun env _ _ => env.entry = 0) (fun _ _ hk _ _ => hk.entry) (by norm_num)
    (by norm_num) th (d := d)
  simpa [μ, Env.start, h0] using this

end Launch

/-- A launch thread's Tensor Memory location is a cell of its CTA's. -/
theorem tmem_cta {d : KDecoded} {fill : Nat} {out : Alloc} {c t n : Nat} {l : Loc}
    (h : ((launch fill out).env d c t).locate (.sp .tmem) 1 n = some l) : ∃ ln col, l = .cell c ln col := by
  simp only [KLaunch.env, Front.threadEnv, KLaunch.locate, Vars.locateIn] at h
  split_ifs at h
  cases h
  exact ⟨_, _, rfl⟩

/-- A launch thread's Tensor Memory span is cells of its CTA's. -/
theorem span_cta {d : KDecoded} {fill : Nat} {out : Alloc} {c t a m k : Nat} {cs : List Loc}
    (h : ((launch fill out).env d c t).span a m k = some cs) : ∀ l ∈ cs, ∃ ln col, l = .cell c ln col := by
  intro l hl
  obtain ⟨j, -, hj⟩ := mapM_mem h l hl
  exact tmem_cta hj

/-- A launch thread's multiply's D is cells of its CTA's. -/
theorem mmaCells_cta {d : KDecoded} {fill : Nat} {out : Alloc} {c t : Nat} {x : Mma} {ds : List Loc}
    (h : ((launch fill out).env d c t).mmaCells x = some ds) : ∀ l ∈ ds, ∃ ln col, l = .cell c ln col := by
  intro l hl
  unfold Env.mmaCells at h
  obtain ⟨_, -, hn⟩ := mapM_mem h l hl
  simp only [Option.bind_eq_bind, Option.bind_fun_some] at hn
  exact tmem_cta hn

/-- A launch thread's `tcgen05.ld` cells are cells of its CTA's. -/
theorem tcCells_cta {d : KDecoded} {fill : Nat} {out : Alloc} {c t : Nat} {sh : TcShape} {pk : Bool} {n a h : Nat}
    {ls : List Loc} (hc : ((launch fill out).env d c t).tcCells sh pk n a h = some ls) :
    ∀ l ∈ ls, ∃ ln col, l = .cell c ln col := by
  intro l hl
  obtain ⟨j, -, hj⟩ := mapM_mem hc l hl
  split_ifs at hj
  exact tmem_cta hj

/-- A launch thread's Tensor Memory location is a cell (`tmem_cta`). -/
theorem tmem_cell {d : KDecoded} {fill : Nat} {out : Alloc} {c t n : Nat} {l : Loc}
    (h : ((launch fill out).env d c t).locate (.sp .tmem) 1 n = some l) : ∃ c' ln col, l = .cell c' ln col :=
  let ⟨ln, col, e⟩ := tmem_cta h; ⟨c, ln, col, e⟩

/-- A launch thread's Tensor Memory span is cells (`span_cta`). -/
theorem span_cells {d : KDecoded} {fill : Nat} {out : Alloc} {c t a m k : Nat} {cs : List Loc}
    (h : ((launch fill out).env d c t).span a m k = some cs) : ∀ l ∈ cs, ∃ c' ln col, l = .cell c' ln col :=
  fun l hl => let ⟨ln, col, e⟩ := span_cta h l hl; ⟨c, ln, col, e⟩

/-- A launch thread's multiply's D is cells (`mmaCells_cta`). -/
theorem mmaCells_cells {d : KDecoded} {fill : Nat} {out : Alloc} {c t : Nat} {x : Mma} {ds : List Loc}
    (h : ((launch fill out).env d c t).mmaCells x = some ds) : ∀ l ∈ ds, ∃ c' ln col, l = .cell c' ln col :=
  fun l hl => let ⟨ln, col, e⟩ := mmaCells_cta h l hl; ⟨c, ln, col, e⟩

/-- A launch thread's `tcgen05.ld` cells are cells (`tcCells_cta`). -/
theorem tcCells_cells {d : KDecoded} {fill : Nat} {out : Alloc} {c t : Nat} {sh : TcShape} {pk : Bool} {n a h : Nat}
    {ls : List Loc} (hc : ((launch fill out).env d c t).tcCells sh pk n a h = some ls) :
    ∀ l ∈ ls, ∃ c' ln col, l = .cell c' ln col :=
  fun l hl => let ⟨ln, col, e⟩ := tcCells_cta hc l hl; ⟨c, ln, col, e⟩


/-! ## Executions of runs stopped anywhere -/

/-- A launch thread's barrier word and its CTA's thread count: barrier 0's word of CTA 0, 64 threads. -/
theorem bar_env {d : KDecoded} {fill : Nat} {out : Alloc} (th : Th fill out) :
    ((launch fill out).env d th.1 th.2).bar 0 = .bar 0 0 ∧ ((launch fill out).env d th.1 th.2).ctaSize = 64 := by
  have : (th.1 : Nat) = 0 := KLaunch.line_cta th.1
  simp [KLaunch.env, Front.threadEnv, KLaunch.nthreads, KLaunch.line, this]

/-- **The CTA's weights sum to its barrier's count** (`KLaunch.line_weight_sum`). -/
theorem th_weight_sum {d : KDecoded} {fill : Nat} {out : Alloc} :
    ∑ t : Th fill out, weight ((launch fill out).env d t.1 t.2) = 64 := by
  rw [← Finset.univ_product_univ, Finset.sum_product]
  simp only [launch, KLaunch.line_weight_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  simp [KLaunch.nctas, KLaunch.line]

/-- A thread's first `bar.sync 0` record precedes its second. -/
theorem bp_lt (t : Nat) : bp 0 t < bp 1 t := by
  unfold bp o0 o32; split_ifs <;> simp_all

/-- A thread's two `bar.sync 0` records are at least two apart. -/
theorem bp_gap (t : Nat) : bp 0 t + 2 ≤ bp 1 t := by
  unfold bp o0 o32; split_ifs <;> simp_all

/-- The index of a barrier arrival: 0 at a thread's first `bar.sync 0` (its record `bp 0 t`), 1 at any other. -/
def rnd {fill : Nat} {out : Alloc} {E : Type} (X : Exec (ids (Th fill out) Nat Nat Loc) E) (e : E) : Nat :=
  match X.ev e with
  | .own t (_, n) _ _ => if n = bp 0 t.2 then 0 else 1
  | _ => 0

/-! ## Records issued past a failed line (D-UB, `Prog.Later`)

An execution judged for `Prog.Undefined` holds each thread's run and, past a failed line, the records it issues later
(`Tail`, proved in `Defined.lean`). The facts below hold over such issued records; over the runs alone, with nothing
past them, `Tail.refl`. -/

/-- **The locations no record past a failed line writes**: the address word's bytes and the parameters'. -/
def Fixed (l : Loc) : Prop := l ∈ ta4 ∨ ∃ nm jj, l = .byte nm none jj

/-- **A record issued past a failed line**, at the lines such records reach (`tail_line`): an access at the barrier's
word is a `bar.sync 0`'s arrival (stage 2) or its wait (stage 3); no access writes a `Fixed` location; no unit access
touches the barrier's word or writes a `Fixed` location. -/
def TailRec (env : Env Reg Loc) (r : StepOut Loc) : Prop :=
  (∀ k j : Nat, ∀ b, (r.own[k]?).bind (·[j]?) = some (Ev.acc b) →
    (env.bar 0 ∈ b.fp → b.fp = [env.bar 0] ∧
      ((k = 2 ∧ j = 0 ∧ ∃ u, b.op = .rmw (.strong (.relaxed, .release) .cta) (.bar (0, none) 0 env.ctaSize (weight env)) none u) ∨
       (k = 3 ∧ ∃ p w, b.op = .read (.strong .acquire .cta) (.wait (.past p)) w))) ∧
    (b.op.writes = true → ∀ l ∈ b.fp, ¬Fixed l)) ∧
  ∀ us ∈ r.unit, ∀ b ∈ us, env.bar 0 ∉ b.fp ∧ (b.op.writes = true → ∀ l ∈ b.fp, ¬Fixed l)

/-- A record arrives at the barrier's word (at its stage 2). -/
def Arr (env : Env Reg Loc) (r : StepOut Loc) : Prop :=
  ∃ j : Nat, ∃ b, (r.own[2]?).bind (·[j]?) = some (Ev.acc b) ∧ env.bar 0 ∈ b.fp

/-- **Thread `t`'s issued records `is` past its run `rs`** (`lane_tail`): each a `TailRec`, meeting at its lane's
words; where there are some, the run passed its first `bar.sync 0`; at most one arrives at the barrier's word, and only
where the run made no arrival at its second. -/
def Tail (env : Env Reg Loc) (t : Nat) (rs is : List (StepOut Loc)) : Prop :=
  rs <+: is ∧ (∀ i r, rs.length ≤ i → is[i]? = some r → TailRec env r ∧ ∀ l o y, Warp.MeetR r l o y → ∃ m, l = env.meet m) ∧
  (rs.length < is.length → bp 0 t + 2 ≤ rs.length) ∧
  ∀ i i' r r', rs.length ≤ i → rs.length ≤ i' → is[i]? = some r → is[i']? = some r' → Arr env r → Arr env r' →
    i = i' ∧ ∀ j y, (bp 1 t, 2, j, y) ∉ positions rs

/-- The runs issue nothing past themselves. -/
theorem Tail.refl {env : Env Reg Loc} {t : Nat} {rs : List (StepOut Loc)} : Tail env t rs rs :=
  ⟨List.prefix_refl _, fun i r hi hr => by simp [List.getElem?_eq_none_iff.2 hi] at hr, fun h => absurd h (lt_irrefl _),
    fun i i' r r' hi _ hr => by simp [List.getElem?_eq_none_iff.2 hi] at hr⟩

/-- **What a releasing strong read-modify-write at CTA scope is**: a thread's arrival at one of its two `bar.sync 0`
(record `bp 0 t` or `bp 1 t`, stage 2), at the barrier's word with its weight toward the CTA's count. -/
theorem shape_arr {env : Env Reg Loc} {t i k j : Nat} {fp : List Loc} {up : Upd} {u : Val}
    (hsh : Shape env t i k j (.acc ⟨fp, .rmw (.strong (.relaxed, .release) .cta) up none u⟩)) :
    (i = bp 0 t ∨ i = bp 1 t) ∧ k = 2 ∧ j = 0 ∧ fp = [env.bar 0] ∧ up = .bar (0, none) 0 env.ctaSize (weight env) := by
  simp only [Shape, Shape0, Shape1, SyncEv, BarEv] at hsh
  cases_type* Or And Exists
  all_goals first
    | (simp at *; done)
    | (simp only [Ev.acc.injEq, Access.mk.injEq, Op.rmw.injEq] at *; simp_all [bp, o0, o32])

/-- At a thread's `bar.sync 0` record, past its warp's rendezvous, each stage holds one event. -/
theorem shape_bar_j {env : Env Reg Loc} {t m k j : Nat} {z : Ev Loc} (hm : m < 2) (hk : 2 ≤ k)
    (hz : Shape env t (bp m t) k j z) : j = 0 := by
  obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
  all_goals simp only [Shape, Shape0, Shape1, SyncEv, BarEv] at hz
  all_goals unfold bp o0 o32 at hz
  all_goals split_ifs at hz
  all_goals cases_type* Or And Exists
  all_goals omega

section Issued

variable {d : KDecoded} {fill : Nat} {out : Alloc} {runs issued : Th fill out → List (StepOut Loc)}
  (hA : ∀ th, ∃ k s, ann ((launch fill out).env d th.1 th.2) th.2 k s (runs th))
  (hT : ∀ th, Tail ((launch fill out).env d th.1 th.2) th.2 (runs th) (issued th))
  {E : Type} {X : Exec (ids (Th fill out) Nat Nat Loc) E} (hx : ((launch fill out).prog d).Executes issued X)
include hA hT hx

omit hx in
/-- **An issued record's event** is its run's, of its position's shape (`shape`), or a record's past the run (`Tail`). -/
theorem pos_cases {t : Th fill out} {i k j : Nat} {y : Ev Loc} (hj : ownAt issued t i k j = some y) :
    (i, k, j, y) ∈ positions (runs t) ∧ Shape ((launch fill out).env d t.1 t.2) t.2 i k j y ∨
      ∃ r, (runs t).length ≤ i ∧ (issued t)[i]? = some r ∧ (r.own[k]?).bind (·[j]?) = some y ∧
        TailRec ((launch fill out).env d t.1 t.2) r ∧
        ∀ l o y, Warp.MeetR r l o y → ∃ m, l = ((launch fill out).env d t.1 t.2).meet m := by
  by_cases hi : i < (runs t).length
  · obtain ⟨k0, s, hs⟩ := hA t
    have hr := ownAt_mem ((ownAt_prefix fun t => (hT t).1).2 hi hj)
    exact .inl ⟨hr, (shape hs).1 _ _ _ _ hr⟩
  · unfold ownAt at hj
    cases hr : (issued t)[i]? with
    | none => simp [hr] at hj
    | some r =>
      rw [hr, Option.bind_some] at hj
      exact .inr ⟨r, by omega, rfl, hj, (hT t).2.1 i r (by omega) hr⟩

omit hx in
/-- **An issued arrival at the barrier's word** is event 0 of stage 2 of a run's first `bar.sync 0` record or of its
second, or of a record past the run that arrives (`Arr`). -/
theorem arr_pos {t : Th fill out} {i k j : Nat} {up : Upd} {u : Val}
    (hj : ownAt issued t i k j = some (.acc ⟨[.bar 0 0], .rmw (.strong (.relaxed, .release) .cta) up none u⟩)) :
    k = 2 ∧ j = 0 ∧ (i = bp 0 t.2 ∧ i < (runs t).length ∨ (i = bp 1 t.2 ∧ ∃ y, (bp 1 t.2, 2, 0, y) ∈ positions (runs t)) ∨
      ∃ r, (runs t).length ≤ i ∧ (issued t)[i]? = some r ∧ Arr ((launch fill out).env d t.1 t.2) r) := by
  rcases pos_cases hA hT hj with ⟨hp, hsh⟩ | ⟨r, hi, hr, hy, htr, -⟩
  · obtain ⟨hi, rfl, rfl, -⟩ := shape_arr hsh
    refine ⟨rfl, rfl, ?_⟩
    rcases hi with rfl | rfl
    · exact .inl ⟨rfl, (positions_prefix (List.prefix_refl _) hp).2⟩
    · exact .inr (.inl ⟨rfl, _, hp⟩)
  · obtain ⟨hb, -⟩ := htr.1 k j _ hy
    rw [(bar_env t).1] at hb
    obtain ⟨-, ⟨rfl, rfl, -⟩ | ⟨-, p, w, hop⟩⟩ := hb (List.mem_singleton_self _)
    · exact ⟨rfl, rfl, .inr (.inr ⟨r, hi, hr, 0, _, hy, by simp [(bar_env t).1]⟩)⟩
    · cases hop

omit hA hx in
/-- **An issued record below a thread's first `bar.sync 0` passed is its run's**: records past the run come only once
the run passed it (`Tail`). -/
theorem run_of_issued {t : Th fill out} {i k j : Nat} {y : Ev Loc} (hj : ownAt issued t i k j = some y)
    (hi : i < bp 0 t.2 + 2) : (i, k, j, y) ∈ positions (runs t) := by
  have hlt : i < (issued t).length := (positions_prefix (List.prefix_refl _) (ownAt_mem hj)).2
  have hrun : i < (runs t).length := by
    by_contra hc
    have := (hT t).2.2.1 (by omega)
    omega
  exact ownAt_mem ((ownAt_prefix fun t => (hT t).1).2 hrun hj)

/-- **Two of a thread's events at one record of its run and stage** are one where the shape places each, of what it
places there, at one index `j0`. -/
theorem own_unique {e e' : E} {t : Th fill out} {i k : Nat} {y y' : Ev Loc}
    (he : X.ev e = .own t (t, i) k y) (he' : X.ev e' = .own t (t, i) k y') (hi : i < (runs t).length) (j0 : Nat)
    (hj : ∀ j z, Shape ((launch fill out).env d t.1 t.2) t.2 i k j z → z = y ∨ z = y' → j = j0) : e = e' := by
  obtain ⟨name, hinj, -, hn, -⟩ := id hx
  obtain ⟨n, j, hr, hnm, hjx⟩ := Prog.own_name hn he
  obtain ⟨n', j', hr', hnm', hjx'⟩ := Prog.own_name hn he'
  obtain rfl := (Prod.mk.inj hr).2
  obtain rfl := (Prod.mk.inj hr').2
  obtain ⟨k0, s, hs⟩ := hA t
  have hrun : ∀ {j z}, ownAt issued t i k j = some z → (i, k, j, z) ∈ positions (runs t) := fun h =>
    ownAt_mem ((ownAt_prefix fun t => (hT t).1).2 hi h)
  obtain rfl := hj j y ((shape hs).1 _ _ _ _ (hrun hjx)) (.inl rfl)
  obtain rfl := hj j' y' ((shape hs).1 _ _ _ _ (hrun hjx')) (.inr rfl)
  exact hinj (hnm.trans hnm'.symm)

/-- **No unit access reaches the barrier's word or writes a `Fixed` location**: a run's are the multiply's reads of the
block (`mma_reads_tile`) and its write of D's cells, the commit's signal of `full` and a `tcgen05.ld`'s reads of cells
(`shape`); a record's past its run, by `TailRec`. -/
theorem unit_quiet (hd : decodeKernelText text = .ok d) {e i : E} {b : Access Loc E .unit} (he : X.ev e = .unit i b) :
    Loc.bar 0 0 ∉ b.fp ∧ (b.op.writes = true → ∀ l ∈ b.fp, ¬Fixed l) := by
  obtain ⟨name, -, -, hn, -⟩ := id hx
  obtain ⟨t, n, u, j, r, b0, -, hr, hb, -, hbm⟩ := Prog.unit_name hn he
  have hw : b.op.writes = b0.op.writes := by
    simpa only [Warp.writes_mapR] using congrArg (fun a : Access Loc _ .unit => a.op.writes) hbm
  have hfp : b.fp = b0.fp := congrArg Access.fp hbm
  rw [hfp, hw]
  obtain ⟨us, hus, hb0⟩ := Warp.bind_getElem_mem hb
  replace hus := List.mem_of_getElem? hus
  replace hb0 := List.mem_of_getElem? hb0
  by_cases hi : n < (runs t).length
  · obtain ⟨k0, s, hs⟩ := hA t
    have hrn : (runs t)[n]? = some r := by
      obtain ⟨tl, htl⟩ := (hT t).1
      rwa [← htl, List.getElem?_append_left hi] at hr
    rcases (shape hs).2 r n (List.mem_zipIdx_iff_getElem?.2 hrn) (List.ne_nil_of_mem hus) with
      ⟨-, ⟨-, a, rd, ds, vs, ws, hok, rfl⟩ | ⟨-, w, rfl⟩⟩ | ⟨-, -, a, ls, x, m, hc, -, hrec⟩
    · simp only [mmaR, List.mem_singleton] at hus
      subst hus
      rcases List.mem_append.1 hb0 with hb0 | hb0
      · obtain ⟨⟨⟨fp, op⟩, v⟩, hp, rfl⟩ := List.mem_map.1 hb0
        obtain ⟨-, f, -, hrd, -⟩ := hok
        rw [KLaunch.line_cta t.1] at hrd
        refine ⟨fun hl => ?_, fun hw => by simp [Op.writes] at hw⟩
        obtain ⟨j', -, hj'⟩ := mma_reads_tile hd hrd _ (List.of_mem_zip hp).1 _ hl
        simp [tileB] at hj'
      · obtain ⟨-, -, -, -, hds, -⟩ := hok
        split_ifs at hb0
        · simp at hb0
        · rw [List.mem_singleton.1 hb0]
          refine ⟨fun hl => ?_, fun _ l hl => ?_⟩ <;> obtain ⟨c', ln, col, hc⟩ := mmaCells_cells hds _ ‹_›
          · simp at hc
          · simp [hc, Fixed, ta4]
    · simp only [commit, List.mem_singleton] at hus
      subst hus
      rw [List.mem_singleton] at hb0
      subst hb0
      simp [Access.signal, full8, Fixed, ta4]
    · have hU : r.unit = [tldU ls x m] := by rcases hrec with ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> rfl
      rw [hU, List.mem_singleton] at hus
      subst hus
      obtain ⟨⟨l, v, k⟩, hp, rfl⟩ := List.mem_map.1 hb0
      obtain ⟨c', ln, col, rfl⟩ := tcCells_cells hc l (List.of_mem_zip hp).1
      simp [Op.writes]
  · simpa only [(bar_env t).1] using ((hT t).2.1 n r (by omega) hr).1.2 us hus b0 hb0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
/-- **The barrier's word** (`Exec.BarWord`): its initial value is the first phase with no arrival; every other event at
it is a thread's arrival or wait at one of its two `bar.sync 0` (`Shape`), or a record's past its run as `TailRec` says
(no unit reaches it, `unit_quiet`); a thread's second arrival (index 1, `rnd`), its run's or a record's past it
(`Tail`: at most one, and only where the run made none), follows its run's wait at its first; the weights sum to the
count (`th_weight_sum`). -/
theorem bar_word (hd : decodeKernelText text = .ok d) :
    X.BarWord (.bar 0 0) 0 0 64 (fun t => weight ((launch fill out).env d t.1 t.2)) (rnd X) := by
  have hct : ∀ t : Th fill out, X.cta t = 0 := fun t => by
    obtain ⟨-, -, -, -, -, hcta, -⟩ := id hx; rw [hcta]; exact KLaunch.one_cta t
  have hro : X.ro = fun a b => a.1 = b.1 ∧ a.2 < b.2 := by obtain ⟨-, -, -, -, hro, -⟩ := id hx; exact hro
  obtain ⟨name, hinj, -, hn, -⟩ := id hx
  have hlen : ∀ {t : Th fill out} {i : Nat} {r : StepOut Loc}, (runs t).length ≤ i → (issued t)[i]? = some r →
      bp 0 t.2 + 2 ≤ (runs t).length := fun hi hr => (hT _).2.2.1 (by have := (List.getElem?_eq_some_iff.1 hr).1; omega)
  refine ⟨?_, ?_, ⟨2, fun t a _ => ?_⟩, fun t a a' ha ha' hr => ?_, fun t a ha hr => ?_, fun _ _ => weight_pos _,
    by simp only [hct, eq_self, Finset.filter_true]; exact th_weight_sum⟩
  · rintro w ⟨l, v, he⟩ hl
    obtain rfl : Loc.bar 0 0 = l := by simpa [Exec.In, Exec.fp, he] using hl
    simp [Exec.wv, he, hx.initial_value he, KLaunch.prog, KLaunch.init, Loc.init, Exec.acc?]
  · intro e hl hi
    cases hev : X.ev e with
    | init l v => exact absurd ⟨l, v, hev⟩ hi
    | own t r k y =>
      obtain ⟨i, jj, rfl, -, hj⟩ := Prog.own_name hn hev
      refine ⟨t, hct t, ?_⟩
      simp only [Exec.In, Exec.fp, hev] at hl
      rcases pos_cases hA hT hj with ⟨-, hsh⟩ | ⟨r, -, -, hy, htr, hme⟩
      · clear hd
        simp only [Shape, Shape0, Shape1, SyncEv, BarEv, (bar_env t).1, (bar_env t).2] at hsh
        cases_type* Or And Exists
        all_goals subst_vars
        all_goals first
          | (simp [Ev.fp, ta4, tile4, tileB, full8, q4, p8, KLaunch.env, Front.threadEnv] at hl; done)
          | (exact absurd (KLaunch.bytes_plain _ _ _ _ _ _ _ ‹_› _ (by simpa [Ev.fp] using hl)) (by simp))
          | (exact absurd (span_cells ‹_› _ (by simpa [Ev.fp] using hl)) (by simp))
          | exact .inl ⟨_, _, _, hev⟩
          | exact .inr ⟨_, _, _, _, hev⟩
      · obtain ⟨⟨fp, op⟩, rfl⟩ : ∃ b, y = .acc b := by
          cases y <;> first
            | exact ⟨_, rfl⟩
            | (simp [Ev.fp] at hl; done)
            | (obtain ⟨m, rfl⟩ := hme _ _ _ ⟨k, jj, hy⟩; simp [Ev.fp, KLaunch.env, Front.threadEnv] at hl)
        obtain ⟨hb, -⟩ := htr.1 k jj _ hy
        rw [(bar_env t).1, (bar_env t).2] at hb
        obtain ⟨hfp, ⟨-, -, u, hop⟩ | ⟨-, p, w, hop⟩⟩ := hb hl <;> simp only at hfp hop <;> subst hfp hop
        · exact .inl ⟨_, _, _, hev⟩
        · exact .inr ⟨_, _, _, _, hev⟩
    | unit i b =>
      simp only [Exec.In, Exec.fp, hev] at hl
      exact absurd hl (unit_quiet hA hT hx hd hev).1
  · unfold rnd; split <;> (try split) <;> omega
  · obtain ⟨r, k, u, he⟩ := ha
    obtain ⟨r', k', u', he'⟩ := ha'
    obtain ⟨i, j, rfl, hnm, hj⟩ := Prog.own_name hn he
    obtain ⟨i', j', rfl, hnm', hj'⟩ := Prog.own_name hn he'
    obtain ⟨rfl, rfl, hi⟩ := arr_pos hA hT hj
    obtain ⟨rfl, rfl, hi'⟩ := arr_pos hA hT hj'
    suffices i = i' by subst this; exact hinj (hnm.trans hnm'.symm)
    simp only [rnd, he, he'] at hr
    have h01 := bp_gap t.2
    obtain ⟨-, -, -, harr⟩ := hT t
    rcases hi with ⟨rfl, -⟩ | ⟨rfl, y, hy⟩ | ⟨r, hl, hrr, ha⟩ <;>
      rcases hi' with ⟨rfl, -⟩ | ⟨rfl, y', hy'⟩ | ⟨r', hl', hrr', ha'⟩
    · rfl
    · simp [show bp 1 t.2 ≠ bp 0 t.2 by omega] at hr
    · have := hlen hl' hrr'; simp [show i' ≠ bp 0 t.2 by omega] at hr
    · simp [show bp 1 t.2 ≠ bp 0 t.2 by omega] at hr
    · rfl
    · exact absurd hy ((harr _ _ _ _ hl' hl' hrr' hrr' ha' ha').2 0 y)
    · have := hlen hl hrr; simp [show i ≠ bp 0 t.2 by omega] at hr
    · exact absurd hy' ((harr _ _ _ _ hl hl hrr hrr ha ha).2 0 y')
    · exact (harr _ _ _ _ hl hl' hrr hrr' ha ha').1
  · obtain ⟨r, k, u, he⟩ := ha
    obtain ⟨i, j, rfl, -, hj⟩ := Prog.own_name hn he
    obtain ⟨rfl, rfl, hi⟩ := arr_pos hA hT hj
    have hi0 : i ≠ bp 0 t.2 := fun h0 => by simp [rnd, he, h0] at hr
    have hl : bp 0 t.2 + 2 ≤ (runs t).length ∧ bp 0 t.2 < i := by
      rcases hi with ⟨h0, -⟩ | ⟨rfl, y, hy⟩ | ⟨r, hl, hrr, -⟩
      · exact absurd h0 hi0
      · exact ⟨le_trans (bp_gap _) (positions_prefix (List.prefix_refl _) hy).2.le, bp_lt _⟩
      · have := hlen hl hrr; omega
    obtain ⟨k0, s, hs⟩ := hA t
    obtain ⟨u0, w0, hu0, hw0⟩ := bar_rounds hs (m := 0) (by norm_num) hl.1
    obtain ⟨a', ha'⟩ := hx.own_event ((ownAt_prefix fun t => (hT t).1).1 (ownAt_of_mem hu0))
    obtain ⟨b, hb⟩ := hx.own_event ((ownAt_prefix fun t => (hT t).1).1 (ownAt_of_mem hw0))
    rw [(bar_env t).1, (bar_env t).2] at ha'
    rw [(bar_env t).1] at hb
    have hrv : X.rv a' = u0 := by simp [Exec.rv, Exec.acc?, ha', Op.mapR, Op.rv?]
    refine ⟨a', b, ⟨_, _, _, ha'⟩, by simp [rnd, ha', he, hi0], ⟨_, _, _, by rw [hrv]; exact hb⟩,
      Prog.po_own hro ha' hb (.inr ⟨rfl, by norm_num⟩), Prog.po_own hro hb he (.inl hl.2)⟩


/-- **A thread's arrival at its `bar.sync 0` of index `m`** and its wait there, where its run passes it: record
`bp m t`, its arrival's index `m`, its wait for the phase `m` (`BarWord.phase`). -/
theorem bar_at (hd : decodeKernelText text = .ok d) (h : X.Admitted) (t : Th fill out) {m : Nat} (hm : m < 2)
    (hl : bp m t.2 + 2 ≤ (runs t).length) :
    ∃ a b w, X.ev a = .own t (t, bp m t.2) 2 (.acc ⟨[.bar 0 0], .rmw (.strong (.relaxed, .release) .cta)
        (.bar (0, none) 0 64 (weight ((launch fill out).env d t.1 t.2))) none (X.rv a)⟩) ∧ rnd X a = m ∧
      X.ev b = .own t (t, bp m t.2) 3 (.acc ⟨[.bar 0 0], .read (.strong .acquire .cta) (.wait (.past m)) w⟩) := by
  obtain ⟨k, s, hs⟩ := hA t
  obtain ⟨u, w, hu, hw⟩ := bar_rounds hs hm hl
  obtain ⟨a, ha⟩ := hx.own_event ((ownAt_prefix fun t => (hT t).1).1 (ownAt_of_mem hu))
  obtain ⟨b, hb⟩ := hx.own_event ((ownAt_prefix fun t => (hT t).1).1 (ownAt_of_mem hw))
  rw [(bar_env t).1, (bar_env t).2] at ha
  rw [(bar_env t).1] at hb
  have hrv : X.rv a = u := by simp [Exec.rv, Exec.acc?, ha, Op.mapR, Op.rv?]
  have hr : rnd X a = m := by
    obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
    · simp [rnd, ha]
    · simp [rnd, ha, (bp_lt t.2).ne']
  rw [show u.phase = m by rw [← hrv, ← hr]; exact (bar_word hA hT hx hd).phase h ⟨_, _, _, ha⟩] at hb
  exact ⟨a, b, w, by rw [hrv]; exact ha, hr, hb⟩

/-- **A wait's phase brings every thread's arrival**: where any thread's wait for phase `m` returned, thread `t` arrived
at its `bar.sync 0` of index `m` (record `bp m t`; `BarWord.arrived`), where `m = 0` or `t` issued nothing past its run
(a record past it may make its second arrival, `arr_pos`). -/
theorem arr_at (hd : decodeKernelText text = .ok d) (h : X.Admitted) {m : Nat} (hm : m < 2) {t' : Th fill out} {b : E}
    (hb : X.WaitsOn (.bar 0 0) m t' b) (t : Th fill out) (hrun : m = 0 ∨ issued t = runs t) :
    ∃ a, X.ev a = .own t (t, bp m t.2) 2 (.acc ⟨[.bar 0 0], .rmw (.strong (.relaxed, .release) .cta)
        (.bar (0, none) 0 64 (weight ((launch fill out).env d t.1 t.2))) none (X.rv a)⟩) ∧ rnd X a = m := by
  have hct : X.cta t = 0 := by obtain ⟨-, -, -, -, -, hcta, -⟩ := id hx; rw [hcta]; exact KLaunch.one_cta t
  obtain ⟨a, ⟨r, k, u, ha⟩, hr⟩ := (bar_word hA hT hx hd).arrived h hb t hct
  obtain ⟨name, -, -, hn, -⟩ := id hx
  obtain ⟨i, j, rfl, -, hj⟩ := Prog.own_name hn ha
  obtain ⟨rfl, -, hi⟩ := arr_pos hA hT hj
  obtain rfl : i = bp m t.2 := by
    obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
    · by_contra hne; simp [rnd, ha, hne] at hr
    · rcases hi with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨r', hl, hr', -⟩
      · simp [rnd, ha] at hr
      · rfl
      · rcases hrun with h0 | he
        · cases h0
        · rw [he, List.getElem?_eq_none_iff.2 hl] at hr'; cases hr'
  exact ⟨a, by rw [show X.rv a = u by simp [Exec.rv, Exec.acc?, ha, Op.mapR, Op.rv?]]; exact ha, hr⟩

end Issued

section Exec

variable {d : KDecoded} {fill : Nat} {out : Alloc} {runs : Th fill out → List (StepOut Loc)}
  (hA : ∀ th, ∃ k s, ann ((launch fill out).env d th.1 th.2) th.2 k s (runs th))
  {E : Type} {X : Exec (ids (Th fill out) Nat Nat Loc) E} (hx : ((launch fill out).prog d).Executes runs X)
include hA hx

/-- **A thread's event** is at a position of its records, of the shape there. -/
theorem own_shape {e : E} {t : Th fill out} {r : Th fill out × Nat} {k : Nat} {y : Ev Loc}
    (he : X.ev e = .own t r k y) : ∃ i j, r = (t, i) ∧ (i, k, j, y) ∈ positions (runs t) ∧
      Shape ((launch fill out).env d t.1 t.2) t.2 i k j y := by
  obtain ⟨name, -, -, hn, -⟩ := hx
  obtain ⟨i, j, rfl, -, hj⟩ := Prog.own_name hn he
  obtain ⟨k, s, hs⟩ := hA t
  exact ⟨i, j, rfl, ownAt_mem hj, (shape hs).1 _ _ _ _ (ownAt_mem hj)⟩

/-- **What a unit event is**, with its issuer, its record's event at stage 0: thread 32's multiply's read of an
operand or its one write of D's cells (record 15), its commit's arrive-on of `full` (record 16), or a warp-0 lane's
`tcgen05.ld` read of a cell at its address (record `17 + o0 t`), reading what the lane loads. -/
theorem unit_shape {e i : E} {b : Access Loc E .unit} (he : X.ev e = .unit i b) :
    ∃ (t : Th fill out) (n : Nat) (x : Ev Loc), X.ev i = .own t (t, n) 0 x ∧
      (((t.2 : Nat) = 32 ∧ n = 15 ∧ ∃ a rd ds vs ws, MmaOk ((launch fill out).env d t.1 t.2) a rd ds vs ws ∧
          (runs t)[15]? = some (mmaR a rd ds vs ws) ∧
          ((∃ p ∈ rd.zip vs, b = ⟨p.1.1, .read .weak (.feed p.1.2) p.2⟩) ∨
            (ds ≠ [] ∧ b = ⟨ds, .write .weak (ws.foldr (fun w acc => w + 2 ^ 32 * acc) 0)⟩))) ∨
        ((t.2 : Nat) = 32 ∧ n = 16 ∧ ∃ w, b = .signal full8 (.mb 1 0) w) ∨
        ((t.2 : Nat) < 32 ∧ n = 17 + o0 t.2 ∧ ∃ a ls x m,
          ((launch fill out).env d t.1 t.2).tcCells .s32x32b false 1 a 0 = some ls ∧ Loaded 4 x m ∧
          ∃ l ∈ ls, b = ⟨[l], .read .weak (.feed .tmem) x⟩)) := by
  have hx' := hx
  obtain ⟨name, -, -, hn, -⟩ := hx'
  obtain ⟨t, n, u, j, r, b0, -, hr, hb, hi, hbm⟩ := Prog.unit_name hn he
  obtain ⟨x, hxi⟩ : ∃ x, X.ev i = .own t (t, n) 0 x := by
    have h := hn i
    rw [hi] at h
    simp only [Prog.evAt, Option.map_eq_some_iff] at h
    obtain ⟨x, hx0, -⟩ := h
    exact ⟨x, Prog.ev_own hn hi hx0⟩
  have hu : r.unit ≠ [] := by rintro h; simp [h] at hb
  refine ⟨t, n, x, hxi, ?_⟩
  obtain ⟨fp, op⟩ := b
  obtain ⟨k, s, hs⟩ := hA t
  rcases (shape hs).2 r n (List.mem_zipIdx_iff_getElem?.2 hr) hu with
    ⟨h32, ⟨rfl, a, rd, ds, vs, ws, hok, rfl⟩ | ⟨rfl, w, rfl⟩⟩ | ⟨ht, rfl, a, ls, xx, m, hc, hl, hrec⟩
  · refine .inl ⟨h32, rfl, a, rd, ds, vs, ws, hok, hr, ?_⟩
    rcases u with _ | u
    · simp only [mmaR, List.getElem?_cons_zero, Option.bind_some] at hb
      rcases List.mem_append.1 (List.mem_of_getElem? hb) with h | h
      · obtain ⟨⟨⟨fp', op'⟩, v⟩, hp, rfl⟩ := List.mem_map.1 h
        refine .inl ⟨((fp', op'), v), hp, ?_⟩
        cases op <;> simp_all [Op.mapR]
      · by_cases hds : ds.isEmpty
        · simp [hds] at h
        · simp only [hds, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at h
          subst h
          refine .inr ⟨by simpa using hds, ?_⟩
          cases op <;> simp_all [Op.mapR]
    · simp [mmaR] at hb
  · refine .inr (.inl ⟨h32, rfl, w, ?_⟩)
    rcases u with _ | u
    · rcases j with _ | j
      · simp only [commit, List.getElem?_cons_zero, Option.bind_some, Option.some.injEq] at hb
        subst hb
        cases op <;> simp_all [Op.mapR, Access.signal]
      · simp [commit] at hb
    · simp [commit] at hb
  · have hU : r.unit = [tldU ls xx m] := by rcases hrec with ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> rfl
    refine .inr (.inr ⟨ht, rfl, a, ls, xx, m, hc, hl, ?_⟩)
    rw [hU] at hb
    rcases u with _ | u
    · simp only [tldU, List.getElem?_cons_zero, Option.bind_some] at hb
      obtain ⟨⟨l, v, k⟩, hp, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? hb)
      obtain ⟨hl', hv⟩ := List.of_mem_zip hp
      simp only [List.mem_singleton, Prod.mk.injEq] at hv
      obtain ⟨rfl, -⟩ := hv
      refine ⟨l, hl', ?_⟩
      cases op <;> simp_all [Op.mapR]
    · simp at hb

/-- **A write of a Tensor Memory cell**: lane 0's grant of the allocated cells (record 3) or its free of them (record
28), each one access of all its unit's cells, or the multiply's one write of D (thread 32's record 15). -/
theorem cell_writer {w : E} {c ln col : Nat} (hw : X.Writes w) (hi : ¬X.IsInit w) (hl : X.In w (.cell c ln col)) :
    (∃ (t : Th fill out) (b : Nat) (cs : List Loc) (u : Val), (t.2 : Nat) = 0 ∧
      ((launch fill out).env d t.1 t.2).span (32 * b) 128 32 = some cs ∧
      X.ev w = .own t (t, 3) 3 (.acc ⟨cs, .rmw .weak (.alloc b 1) none u⟩)) ∨
    (∃ (t : Th fill out) (a : Nat) (cs : List Loc) (u : Val), (t.2 : Nat) = 0 ∧
      ((launch fill out).env d t.1 t.2).span a 128 32 = some cs ∧
      X.ev w = .own t (t, 28) 2 (.acc ⟨cs, .rmw .weak (.dealloc a 1) none u⟩)) ∨
    (∃ (t : Th fill out) (i : E) (x : Ev Loc) (a : Nat) (rd : List (List Loc × AsyncOperand)) (ds : List Loc)
      (vs : List Val) (ws : List Nat), (t.2 : Nat) = 32 ∧ X.ev i = .own t (t, 15) 0 x ∧
      MmaOk ((launch fill out).env d t.1 t.2) a rd ds vs ws ∧ (runs t)[15]? = some (mmaR a rd ds vs ws) ∧
      X.ev w = .unit i ⟨ds, .write .weak (ws.foldr (fun w acc => w + 2 ^ 32 * acc) 0)⟩) := by
  cases hev : X.ev w with
  | init l v => exact absurd ⟨l, v, hev⟩ hi
  | own t r k y =>
    simp only [Exec.In, Exec.fp, Exec.Writes, Exec.acc?, hev] at hl hw
    obtain ⟨i, j, rfl, -, hsh⟩ := own_shape hA hx hev
    simp only [Shape, Shape0, Shape1, SyncEv, BarEv] at hsh
    cases_type* Or And Exists
    all_goals subst_vars
    all_goals first
      | (simp [Ev.fp, Op.mapR, Op.writes, ta4, tile4, tileB, full8, q4, p8, KLaunch.env, Front.threadEnv] at hl hw; done)
      | (exact absurd (KLaunch.bytes_plain _ _ _ _ _ _ _ ‹_› _ (by simpa [Ev.fp] using hl)) (by simp))
      | (exact .inl ⟨t, _, _, _, by omega, ‹_›, rfl⟩)
      | (exact .inr (.inl ⟨t, _, _, _, by omega, ‹_›, rfl⟩))
  | unit i b =>
    simp only [Exec.In, Exec.fp, Exec.Writes, Exec.acc?, hev] at hl hw
    obtain ⟨t, n, x, hxi, ⟨h32, rfl, a, rd, ds, vs, ws, hok, hr, ⟨p, -, rfl⟩ | ⟨-, rfl⟩⟩ | ⟨-, -, w', rfl⟩ |
      ⟨-, -, a, ls, x', m, -, -, l, -, rfl⟩⟩ := unit_shape hA hx hev
    · simp [Op.writes] at hw
    · exact .inr (.inr ⟨t, i, x, a, rd, ds, vs, ws, h32, hxi, hok, hr, rfl⟩)
    · simp [Access.signal, full8] at hl
    · simp [Op.writes] at hw

/-- **A write of the mbarrier `full`**: lane 0's `mbarrier.init` (record 12) or the commit's arrive-on, issued by thread
32's record 16. -/
theorem full_writer {w : E} {l : Loc} (hw : X.Writes w) (hi : ¬X.IsInit w) (hl : X.In w l) (h8 : l ∈ full8) :
    (∃ t : Th fill out, (t.2 : Nat) = 0 ∧ X.ev w = .own t (t, 12) 0 (.acc ⟨full8, .fresh c1⟩)) ∨
    (∃ (t : Th fill out) (i : E) (x : Ev Loc) (v : Val), (t.2 : Nat) = 32 ∧ X.ev i = .own t (t, 16) 0 x ∧
      X.ev w = .unit i (.signal full8 (.mb 1 0) v)) := by
  simp only [full8, List.mem_map, List.mem_range] at h8
  obtain ⟨jj, -, rfl⟩ := h8
  cases hev : X.ev w with
  | init l v => exact absurd ⟨l, v, hev⟩ hi
  | own t r k y =>
    simp only [Exec.In, Exec.fp, Exec.Writes, Exec.acc?, hev] at hl hw
    obtain ⟨i, j, rfl, -, hsh⟩ := own_shape hA hx hev
    simp only [Shape, Shape0, Shape1, SyncEv, BarEv] at hsh
    cases_type* Or And Exists
    all_goals subst_vars
    all_goals first
      | (simp [Ev.fp, Op.mapR, Op.writes, ta4, tile4, tileB, q4, p8, KLaunch.env, Front.threadEnv] at hl hw; done)
      | (exact absurd (KLaunch.bytes_plain _ _ _ _ _ _ _ ‹_› _ (by simpa [Ev.fp] using hl)) (by simp))
      | (exact absurd (span_cells ‹_› _ (by simpa [Ev.fp] using hl)) (by simp))
      | (exact .inl ⟨t, by omega, by simp [full8]⟩)
  | unit i b =>
    simp only [Exec.In, Exec.fp, Exec.Writes, Exec.acc?, hev] at hl hw
    obtain ⟨t, n, x, hxi, ⟨-, rfl, a, rd, ds, vs, ws, hok, -, ⟨p, -, rfl⟩ | ⟨-, rfl⟩⟩ | ⟨h32, rfl, v, rfl⟩ |
      ⟨-, -, a, ls, x', m, -, -, l, -, rfl⟩⟩ := unit_shape hA hx hev
    · simp [Op.writes] at hw
    · obtain ⟨-, -, -, -, hds, -⟩ := hok
      obtain ⟨c', ln, col, hc⟩ := mmaCells_cells hds _ hl
      simp at hc
    · exact .inr ⟨t, i, x, v, h32, hxi, by simp [full8]⟩
    · simp [Op.writes] at hw

/-- **The commit's unit has one event**: its arrive-on. -/
theorem commit_unique {e e' i : E} {b b' : Access Loc E .unit} (he : X.ev e = .unit i b) (he' : X.ev e' = .unit i b')
    {t : Th fill out} {x : Ev Loc} (hi : X.ev i = .own t (t, 16) 0 x) (h32 : (t.2 : Nat) = 32) : e = e' := by
  have hx' := hx
  obtain ⟨name, hinj, -, hn, -⟩ := hx'
  obtain ⟨n0, j0, hr0, hnm0, -⟩ := Prog.own_name hn hi
  obtain rfl := (Prod.mk.inj hr0).2
  have key : ∀ {e : E} {b : Access Loc E .unit}, X.ev e = .unit i b → name e = .unit t 16 j0 0 := by
    intro e b he
    obtain ⟨t1, n1, u1, j1, r1, b1, hn1, hr1, hb1, hi1, -⟩ := Prog.unit_name hn he
    rw [hnm0] at hi1
    simp only [Name.own.injEq] at hi1
    obtain ⟨rfl, rfl, -, rfl⟩ := hi1
    have hu : r1.unit ≠ [] := by rintro h; simp [h] at hb1
    obtain ⟨k, s, hs⟩ := hA t
    rcases (shape hs).2 _ _ (List.mem_zipIdx_iff_getElem?.2 hr1) hu with ⟨-, ⟨h16, -⟩ | ⟨-, w, rfl⟩⟩ | ⟨ht, -⟩
    · omega
    · have : j1 = 0 := by
        rcases j0 with _ | j0 <;> rcases j1 with _ | j1 <;> simp [commit] at hb1 ⊢
      rw [hn1, this]
    · omega
  exact hinj ((key he).trans (key he').symm)

/-- **A read of the mbarrier `full`** is strong, generic and of `full`'s eight bytes: a wait loop's attempt or wait,
or the commit's arrive-on; no operand read of the multiply (its bytes are the block's, `mma_reads_tile`). -/
theorem full_reader (hd : decodeKernelText text = .ok d) {b : E} (hb : X.Reads b) (hi : ¬X.IsInit b) {l : Loc}
    (hl : X.In b l) (h8 : l ∈ full8) : X.strong b = true ∧ X.proxy b = .generic ∧ X.fp b = full8 := by
  simp only [full8, List.mem_map, List.mem_range] at h8
  obtain ⟨jj, -, rfl⟩ := h8
  cases hev : X.ev b with
  | init l v => exact absurd ⟨l, v, hev⟩ hi
  | own t r k y =>
    clear hd
    simp only [Exec.In, Exec.fp, Exec.Reads, Exec.acc?, hev] at hl hb
    obtain ⟨i, j, rfl, -, hsh⟩ := own_shape hA hx hev
    simp only [Shape, Shape0, Shape1, SyncEv, BarEv] at hsh
    cases_type* Or And Exists
    all_goals subst_vars
    all_goals first
      | (simp [Ev.fp, Op.mapR, Op.reads, ta4, tile4, tileB, q4, p8, KLaunch.env, Front.threadEnv] at hl hb; done)
      | (exact absurd (span_cells ‹_› _ (by simpa [Ev.fp] using hl)) (by simp))
      | simp [Exec.strong, Exec.scope?, Exec.proxy, Exec.acc?, Exec.fp, hev, Ev.fp, Op.mapR, Op.scope?]
  | unit i b' =>
    simp only [Exec.In, Exec.fp, Exec.Reads, Exec.acc?, hev] at hl hb
    have h0 : ∀ t : Th fill out, (t.1 : Nat) = 0 := fun t => KLaunch.line_cta t.1
    obtain ⟨t, n, x, hxi, ⟨-, rfl, a, rd, ds, vs, ws, hok, -, ⟨p, hp, rfl⟩ | ⟨-, rfl⟩⟩ | ⟨-, -, v, rfl⟩ |
      ⟨-, -, a, ls, x', m, hc, -, l, hl', rfl⟩⟩ := unit_shape hA hx hev
    · obtain ⟨-, f, -, hrd, -⟩ := hok
      rw [h0 t] at hrd
      obtain ⟨j', -, hj'⟩ := mma_reads_tile hd hrd p.1 (List.of_mem_zip hp).1 _ hl
      simp [tileB] at hj'
    · obtain ⟨-, -, -, -, hds, -⟩ := hok
      obtain ⟨c', ln, col, hc⟩ := mmaCells_cells hds _ hl
      simp at hc
    · simp [Exec.strong, Exec.scope?, Exec.proxy, Exec.acc?, Exec.fp, hev, Access.signal, Op.scope?, Op.operand?, Op.obj, Upd.obj]
    · obtain ⟨c', ln, col, rfl⟩ := tcCells_cells hc l hl'
      simp at hl

/-- An access of `full`'s eight bytes, not an initial value, is performed in CTA 0. -/
theorem cta_full {e : E} (hfp : X.fp e = full8) (hi : ¬X.IsInit e) : X.ctaOf e = 0 := by
  have hx' := hx
  obtain ⟨-, -, -, -, -, hcta, -, -, hhome, -⟩ := hx'
  have h0 : ∀ t : Th fill out, (t.1 : Nat) = 0 := fun t => KLaunch.line_cta t.1
  unfold Exec.ctaOf
  cases hev : X.ev e with
  | init l v => exact absurd ⟨l, v, hev⟩ hi
  | own t r k y => simp [Exec.thOf, hev, hcta, KLaunch.prog, h0]
  | unit i b =>
    have hb : b.fp = full8 := by simpa [Exec.fp, hev] using hfp
    cases hth : X.thOf e with
    | none => rfl
    | some t =>
      simp only [hb]
      cases hfd : full8.find? (X.space · = .shared) with
      | none => simp [hcta, KLaunch.prog, h0]
      | some l =>
        have hl := List.mem_of_find?_eq_some hfd
        simp only [full8, List.mem_map, List.mem_range] at hl
        obtain ⟨j, -, rfl⟩ := hl
        simp [hhome, KLaunch.prog, Loc.home]


/-- **Thread 32's commit issue** (record 16). -/
theorem commit_issue {i : E} {t : Th fill out} {x : Ev Loc} (hi : X.ev i = .own t (t, 16) 0 x)
    (h32 : (t.2 : Nat) = 32) : x = .issue .commit := by
  obtain ⟨ii, jj, hr, -, hsh⟩ := own_shape hA hx hi
  obtain rfl : (16 : Nat) = ii := (Prod.mk.inj hr).2
  simp only [Shape, Shape0, Shape1, SyncEv, BarEv, o32, h32, ↓reduceIte] at hsh
  cases_type* Or And Exists <;> omega

/-- **A read of the mbarrier `full`**: a warp-0 lane's wait loop (record `15 + o0 t`), or the commit's arrive-on. -/
theorem full_read_at (hd : decodeKernelText text = .ok d) {b : E} (hb : X.Reads b) (hi : ¬X.IsInit b) {l : Loc}
    (hl : X.In b l) (h8 : l ∈ full8) :
    (∃ (t : Th fill out) (k : Nat) (a : Op Empty .thread), (t.2 : Nat) < 32 ∧
      X.ev b = .own t (t, 15 + o0 t.2) k (.acc ⟨full8, a⟩) ∧ X.tcgen05 b = false) ∨
    (∃ (t : Th fill out) (i : E) (x : Ev Loc) (v : Val), (t.2 : Nat) = 32 ∧ X.ev i = .own t (t, 16) 0 x ∧
      X.ev b = .unit i (.signal full8 (.mb 1 0) v)) := by
  simp only [full8, List.mem_map, List.mem_range] at h8
  obtain ⟨jj, -, rfl⟩ := h8
  cases hev : X.ev b with
  | init l v => exact absurd ⟨l, v, hev⟩ hi
  | own t r k y =>
    clear hd
    simp only [Exec.In, Exec.fp, Exec.Reads, Exec.acc?, hev] at hl hb
    obtain ⟨i, j, rfl, -, hsh⟩ := own_shape hA hx hev
    simp only [Shape, Shape0, Shape1, SyncEv, BarEv] at hsh
    cases_type* Or And Exists
    all_goals subst_vars
    all_goals first
      | (simp [Ev.fp, Op.mapR, Op.reads, ta4, tile4, tileB, q4, p8, KLaunch.env, Front.threadEnv] at hl hb; done)
      | (exact absurd (span_cells ‹_› _ (by simpa [Ev.fp] using hl)) (by simp))
      | exact .inl ⟨t, _, _, ‹_›, rfl, by simp [Exec.tcgen05, hev]⟩
  | unit i b' =>
    simp only [Exec.In, Exec.fp, Exec.Reads, Exec.acc?, hev] at hl hb
    have h0 : ∀ t : Th fill out, (t.1 : Nat) = 0 := fun t => KLaunch.line_cta t.1
    obtain ⟨t, n, x, hxi, ⟨-, rfl, a, rd, ds, vs, ws, hok, -, ⟨p, hp, rfl⟩ | ⟨-, rfl⟩⟩ | ⟨h32, rfl, v, rfl⟩ |
      ⟨-, -, a, ls, x', m, hc, -, l, hl', rfl⟩⟩ := unit_shape hA hx hev
    · obtain ⟨-, f, -, hrd, -⟩ := hok
      rw [h0 t] at hrd
      obtain ⟨j', -, hj'⟩ := mma_reads_tile hd hrd p.1 (List.of_mem_zip hp).1 _ hl
      simp [tileB] at hj'
    · simp [Op.reads] at hb
    · exact .inr ⟨t, i, x, v, h32, hxi, rfl⟩
    · obtain ⟨c', ln, col, rfl⟩ := tcCells_cells hc l hl'
      simp at hl

/-- **`bar.sync 0` publishes `mbarrier.init`**: lane 0's init (record 12) is caused before every read of `full`. A
warp-0 lane's wait loop follows its wait at the first `bar.sync 0`, lane 0's arrival there follows the init
(`BarWord.publish`); the commit's arrive-on is issued by thread 32 after its wait there and its after-fence (record 8),
through which program order passes to the commit's issue (`CausalPo`), so the init reaches the issue (D-INIT,
`Exec.MbarInitSignal`, `Copy.init_signal`). -/
theorem init_cause (hd : decodeKernelText text = .ok d) (h : X.Admitted) {i0 : E} {t0 : Th fill out}
    (hi0 : X.ev i0 = .own t0 (t0, 12) 0 (.acc ⟨full8, .fresh c1⟩)) (h00 : (t0.2 : Nat) = 0) :
    ∀ b, X.Reads b → X.SameFp b i0 → ¬X.IsInit b → X.Cause i0 b := by
  classical
  intro b hb hbl hbi
  have hro : X.ro = fun a b => a.1 = b.1 ∧ a.2 < b.2 := by obtain ⟨-, -, -, -, hro, -⟩ := hx; exact hro
  have hbw := bar_word hA (fun _ => .refl) hx hd
  have hbp0 : bp 0 t0.2 = 13 := by simp [bp, o0, h00]
  have hl0 : X.In b (.byte "full" (some (0, none)) 0) :=
    (hbl _).2 (by simp [Exec.In, Exec.fp, hi0, Ev.fp, full8])
  rcases full_read_at hA hx hd hb hbi hl0 (by simp [full8]) with ⟨t, k, a, ht, hb', hbt⟩ | ⟨t32, ic, x, v, h32, hic, hb'⟩
  · obtain ⟨-, bw, w, -, -, hbw'⟩ := bar_at hA (fun _ => .refl) hx hd h t (m := 0) (by norm_num)
      (by have := hx.upTo.own_lt hb'; simp only [bp, ht, ↓reduceIte]; omega)
    obtain ⟨a0, ha0, hr0⟩ := arr_at hA (fun _ => .refl) hx hd h (m := 0) (by norm_num) ⟨_, _, _, hbw'⟩ t0 (.inr rfl)
    rw [hbp0] at ha0
    have hia0 : X.CausalPo i0 a0 := hx.access_order hi0 ha0 (.inl (by norm_num))
    exact hbw.publish h ⟨_, _, _, ha0⟩ ⟨_, _, _, hbw'⟩ hr0.le hia0
      (hx.access_order hbw' hb' (.inl (by simp only [bp, ht, ↓reduceIte]; omega))
        ((by simp [Exec.tcgen05, hbw'] : X.tcgen05 bw = false).trans hbt.symm)) (proxy_own hi0) (proxy_own hb')
  · have h17 := hx.upTo.own_lt hic
    obtain ⟨-, bw, w, -, -, hbw'⟩ := bar_at hA (fun _ => .refl) hx hd h t32 (m := 0) (by norm_num)
      (by rw [show bp 0 t32.2 = 3 by simp [bp, h32]]; omega)
    obtain ⟨a0, ha0, hr0⟩ := arr_at hA (fun _ => .refl) hx hd h (m := 0) (by norm_num) ⟨_, _, _, hbw'⟩ t0 (.inr rfl)
    rw [hbp0] at ha0
    have hia0 : X.CausalPo i0 a0 := hx.access_order hi0 ha0 (.inl (by norm_num))
    have hbp32 : bp 0 t32.2 = 3 := by simp [bp, h32]
    rw [hbp32] at hbw'
    obtain ⟨k32, s32, hs32⟩ := hA t32
    obtain ⟨f, hf⟩ := hx.own_event (ownAt_of_mem ((run_has hs32).1 h32 (by omega)))
    have hsync := hbw.sync h ⟨_, _, _, ha0⟩ ⟨_, _, _, hbw'⟩ hr0.le
    have hbase : X.BasePath i0 ic :=
      .tail (.tail (.tail (.single (hia0.edge)) (hsync.edge (not_restrictedFence_acc ha0) (not_restrictedFence_acc hbw')))
        (CausalPo.edge (.of (Prog.po_own hro hbw' hf (.inl (by norm_num)))
          (by simp [Exec.tcAfterFence, hf]) (Exec.allocator_read hbw'))))
        (CausalPo.edge (.of (Prog.po_own hro hf hic (.inl (by norm_num)))
          (by simp [Exec.tcgen05, hf, hic, commit_issue hA hx hic h32, AsyncOp.tcgen05, AsyncOp.committed]) (Exec.allocator_fence hf)))
    exact Copy.init_signal hi0 hb' rfl hbase

/-- **The grant is caused before the multiply's write of D**: lane 0's grant of the allocated cells (record 3), a
synchronous `tcgen05` instruction, reaches its arrival (`BaseCause.of_allocator`) at the first `bar.sync 0`, with which thread 32's wait there synchronizes (`BarWord.sync`); the wait
precedes thread 32's after-fence (record 8), which passes program order to the multiply's issue (record 15, `CausalPo`),
whose write of D is the issue's access; both generic (`proxy_tmem`). `rf_between`'s first side. -/
theorem grant_cause (hd : decodeKernelText text = .ok d) (h : X.Admitted) {g : E} {t0 : Th fill out} {b : Nat}
    {cs : List Loc} {u : Val} (hg : X.ev g = .own t0 (t0, 3) 3 (.acc ⟨cs, .rmw .weak (.alloc b 1) none u⟩))
    (h00 : (t0.2 : Nat) = 0) {t32 : Th fill out} (h32 : (t32.2 : Nat) = 32) {j x : E} {a : Nat} {ds : List Loc}
    {n : Nat} {lx : Loc} (hj : X.ev j = .own t32 (t32, 15) 0 (.issue (.mma a (128, 8))))
    (hxw : X.ev x = .unit j ⟨ds, .write .weak n⟩) (hlx : lx ∈ ds) (hcell : ∃ c ln col, lx = .cell c ln col) :
    X.Cause g x := by
  classical
  have hro : X.ro = fun a b => a.1 = b.1 ∧ a.2 < b.2 := by obtain ⟨-, -, -, -, hro, -⟩ := hx; exact hro
  have hbw := bar_word hA (fun _ => .refl) hx hd
  have h16 := hx.upTo.own_lt hj
  obtain ⟨-, bw, w, -, -, hbw'⟩ := bar_at hA (fun _ => .refl) hx hd h t32 (m := 0) (by norm_num)
    (by rw [show bp 0 t32.2 = 3 by simp [bp, h32]]; omega)
  obtain ⟨a0, ha0, hr0⟩ := arr_at hA (fun _ => .refl) hx hd h (m := 0) (by norm_num) ⟨_, _, _, hbw'⟩ t0 (.inr rfl)
  have hbp0 : bp 0 t0.2 = 13 := by simp [bp, o0, h00]
  rw [hbp0] at ha0
  have hbp32 : bp 0 t32.2 = 3 := by simp [bp, h32]
  rw [hbp32] at hbw'
  obtain ⟨k32, s32, hs32⟩ := hA t32
  obtain ⟨f, hf⟩ := hx.own_event (ownAt_of_mem ((run_has hs32).1 h32 (by omega)))
  have hsync := hbw.sync h ⟨_, _, _, ha0⟩ ⟨_, _, _, hbw'⟩ hr0.le
  have hbase : X.BasePath a0 j :=
    .tail (.tail (.single (hsync.edge (not_restrictedFence_acc ha0) (not_restrictedFence_acc hbw')))
      (CausalPo.edge (.of (Prog.po_own hro hbw' hf (.inl (by norm_num)))
        (by simp [Exec.tcAfterFence, hf]) (Exec.allocator_read hbw'))))
      (CausalPo.edge (.of (Prog.po_own hro hf hj (.inl (by norm_num)))
        (by simp [Exec.tcgen05, hf, hj, AsyncOp.tcgen05, AsyncOp.committed]) (Exec.allocator_fence hf)))
  have htm : X.space lx = .tmem := by
    obtain ⟨c, ln, col, rfl⟩ := hcell
    rw [hx.space]
    rfl
  exact .inl (((BaseCause.of_allocator (Prog.po_own hro hg ha0 (.inl (by norm_num)))
      (by simp [Exec.allocator, Exec.tcgen05, Exec.acc?, hg])).path
        (hbase.trans (Exec.IssueEdge.base ⟨Exec.obj_unit hxw, by simp [Exec.issueOf, hxw]⟩))).one_proxy
    (fun he => by subst he; rw [hxw] at hg; cases hg)
    ((proxy_own hg).trans (proxy_tmem (l := lx) (by simpa [Exec.fp, hxw] using hlx) htm
      (by simp [Exec.operand?, Exec.acc?, hxw, Op.operand?])).symm) (.inl (proxy_own hg)))

/-- **A lane's read of a cell is caused before lane 0's free**: the read is reported by the lane's `tcgen05.wait::ld`
(`ld_reports`), whose completion (record `18 + o0 t`) precedes its before-fence (record `24 + o0 t`) and its arrival
at the second `bar.sync 0`; lane 0's wait there (for phase 1, `bar_at`) synchronizes with it (`BarWord.sync`) and
precedes the free (record 28), an allocator's step (`BaseCause.to_allocator`; the after-fence
between, record 27, passes nothing on, D-ORD); both generic (`proxy_tmem`). `rf_between`'s second side. -/
theorem free_cause (hd : decodeKernelText text = .ok d) (h : X.Admitted) {t : Th fill out} (ht : (t.2 : Nat) < 32)
    {i y : E} {v : Val} {ly : Loc} (hi : X.ev i = .own t (t, 17 + o0 t.2) 0 (.issue .tcLd))
    (hy : X.ev y = .unit i ⟨[ly], .read .weak (.feed .tmem) v⟩) (hly : ∃ c ln col, ly = .cell c ln col) {g : E}
    {t0 : Th fill out} (h00 : (t0.2 : Nat) = 0) {a : Nat} {cs : List Loc} {u : Val}
    (hg : X.ev g = .own t0 (t0, 28) 2 (.acc ⟨cs, .rmw .weak (.dealloc a 1) none u⟩)) : X.Cause y g := by
  classical
  have hro : X.ro = fun a b => a.1 = b.1 ∧ a.2 < b.2 := by obtain ⟨-, -, -, -, hro, -⟩ := hx; exact hro
  have hbw := bar_word hA (fun _ => .refl) hx hd
  -- lane 0: its second wait
  have h29 := hx.upTo.own_lt hg
  have hbp0 : bp 1 t0.2 = 26 := by simp [bp, o0, h00]
  obtain ⟨-, bw, w0, -, -, hbw0⟩ := bar_at hA (fun _ => .refl) hx hd h t0 (m := 1) (by norm_num) (by rw [hbp0]; omega)
  -- the lane: its second arrival, the load's completion, its before-fence
  obtain ⟨a2, ha2, hr2⟩ := arr_at hA (fun _ => .refl) hx hd h (m := 1) (by norm_num) ⟨_, _, _, hbw0⟩ t (.inr rfl)
  rw [hbp0] at hbw0
  have hbpt : bp 1 t.2 = 25 + o0 t.2 := by simp [bp, ht]
  rw [hbpt] at ha2
  have h26 := hx.upTo.own_lt ha2
  obtain ⟨k, s, hs⟩ := hA t
  obtain ⟨hdn, hbf⟩ := (run_has hs).2.1 ht (by omega)
  obtain ⟨sd, hsd⟩ := hx.own_event (ownAt_of_mem hdn)
  obtain ⟨bf, hbf'⟩ := hx.own_event (ownAt_of_mem hbf)
  have hsync := hbw.sync h ⟨_, _, _, ha2⟩ ⟨_, _, _, hbw0⟩ hr2.le
  have hrep : X.CompletedBy y sd := ld_reports ⟨by simp [Exec.issueOf, hy], by simp [Exec.asyncOp, hi]⟩
    (Exec.obj_unit hy) (Prog.po_own hro hi hsd (.inl (by omega))) hsd
  have hbase : X.BasePath sd bw :=
    .tail (.tail
      (.single (CausalPo.edge (.of (Prog.po_own hro hsd hbf' (.inl (by omega)))
        (by simp [Exec.tcgen05, hsd, hbf']) (Exec.allocator_wait hsd))))
      (CausalPo.edge (.of (Prog.po_own hro hbf' ha2 (.inl (by omega)))
        (.inr (.inl (by simp [Exec.tcBeforeFence, hbf']))) (Exec.allocator_fence hbf'))))
      (hsync.edge (not_restrictedFence_acc ha2) (not_restrictedFence_acc hbw0))
  have htm : X.space ly = .tmem := by
    obtain ⟨c, ln, col, rfl⟩ := hly
    rw [hx.space]
    rfl
  have hpy : X.proxy y = .generic := proxy_tmem (l := ly) (by simp [Exec.fp, hy]) htm (by simp [Exec.operand?, Exec.acc?, hy, Op.operand?])
  exact ((hrep.reach.path hbase).to_allocator (Prog.po_own hro hbw0 hg (.inl (by norm_num)))
    (by simp [Exec.allocator, Exec.tcgen05, hbw0]) (by simp [Exec.allocator, Exec.tcgen05, Exec.acc?, hg])).cause
    (fun he => by subst he; rw [hy] at hg; cases hg) hpy (proxy_own hg)

/-- **The multiply's unit writes once**: two writes of its unit are one event, its record's one write of D (`mmaR`), a
unit event named by its body's index (`Prog.unit_name`). -/
theorem mma_write_unique {j x x' : E} {t32 : Th fill out} {y : Ev Loc} (hj : X.ev j = .own t32 (t32, 15) 0 y)
    {b b' : Access Loc E .unit} (hxw : X.ev x = .unit j b) (hxw' : X.ev x' = .unit j b') (hw : X.Writes x)
    (hw' : X.Writes x') : x = x' := by
  have hx' := hx
  obtain ⟨name, hinj, -, hn, -⟩ := hx'
  obtain ⟨n0, j0, hr0, hnm0, -⟩ := Prog.own_name hn hj
  obtain rfl := (Prod.mk.inj hr0).2
  obtain ⟨t1, n1, u1, j1, r1, b1, -, hr1, hb1, hi1, -⟩ := Prog.unit_name hn hxw
  rw [hnm0] at hi1
  simp only [Name.own.injEq] at hi1
  obtain ⟨rfl, rfl, -, rfl⟩ := hi1
  have hu : r1.unit ≠ [] := by rintro h; simp [h] at hb1
  obtain ⟨k, s, hs⟩ := hA t32
  rcases (shape hs).2 _ _ (List.mem_zipIdx_iff_getElem?.2 hr1) hu with
    ⟨-, ⟨-, a, rd, ds, vs, ws, -, rfl⟩ | ⟨h17, -⟩⟩ | ⟨-, h18, -⟩
  · obtain rfl : j0 = 0 := by rcases j0 with _ | j0; rfl; simp [mmaR] at hb1
    have idx : ∀ {e : E} {b : Access Loc E .unit}, X.ev e = .unit j b → X.Writes e →
        name e = .unit t32 15 0 (rd.zip vs).length := by
      intro e b he hwe
      obtain ⟨t2, n2, u2, j2, r2, b2, hn2, hr2, hb2, hi2, hm2⟩ := Prog.unit_name hn he
      rw [hnm0] at hi2
      simp only [Name.own.injEq] at hi2
      obtain ⟨rfl, rfl, -, rfl⟩ := hi2
      rw [hr1] at hr2
      cases hr2
      rw [hn2]
      congr 1
      simp only [mmaR, List.getElem?_cons_zero, Option.bind_some] at hb2
      simp only [Exec.Writes, Exec.acc?, he, Option.any_some] at hwe
      obtain ⟨fp, op⟩ := b
      by_cases hlt : j2 < (rd.zip vs).length
      · rw [List.getElem?_append_left (by simpa using hlt)] at hb2
        simp only [List.getElem?_map, Option.map_eq_some_iff] at hb2
        obtain ⟨_, -, rfl⟩ := hb2
        cases op <;> simp_all [Op.mapR, Op.writes]
      · rw [List.getElem?_append_right (by rw [List.length_map]; exact Nat.le_of_not_lt hlt)] at hb2
        have := (List.getElem?_eq_some_iff.1 hb2).1
        simp only [List.length_map] at this
        split at this
        · simp only [List.length_nil] at this; omega
        · simp only [List.length_singleton] at this; omega
    exact hinj ((idx hxw hw).trans (idx hxw' hw').symm)
  · omega
  · omega

/-- **The hand-off**: the multiply's write of D is caused before a lane's `tcgen05.ld` read of a cell, where the lane's
wait loop's acquiring wait (record `15 + o0 t`) returned phase 0's completion and its after-fence (record `16 + o0 t`)
precedes the load's issue (record `17 + o0 t`). `mbarrier.init` is caused before every read of `full`
(`init_cause`). The commit's arrive-on reports the multiply (`commit_reports`); it is `full`'s only write but the init
(`full_writer`), strong, releasing, and morally strong with every reader (`full_reader`), so the wait synchronizes with
it (`mb_rep_after_fence`). -/
theorem handoff (hd : decodeKernelText text = .ok d) (h : X.Admitted) {i0 : E} {t0 : Th fill out}
    (hi0 : X.ev i0 = .own t0 (t0, 12) 0 (.acc ⟨full8, .fresh c1⟩)) (h00 : (t0.2 : Nat) = 0)
    {t32 : Th fill out} (h32 : (t32.2 : Nat) = 32) {j x ic sg : E} {a : Nat} {ds : List Loc} {n : Nat} {lx : Loc}
    {v' : Val} (hj : X.ev j = .own t32 (t32, 15) 0 (.issue (.mma a (128, 8))))
    (hxw : X.ev x = .unit j ⟨ds, .write .weak n⟩) (hlx : lx ∈ ds) (hcell : ∃ c ln col, lx = .cell c ln col)
    (hic : X.ev ic = .own t32 (t32, 16) 0 (.issue .commit)) (hsg : X.ev sg = .unit ic (.signal full8 (.mb 1 0) v'))
    {t : Th fill out} {q f i y : E} {w v : Val} {ly : Loc}
    (hq : X.ev q = .own t (t, 15 + o0 t.2) 1 (.acc ⟨full8, .read (.strong .acquire .cta) (.wait (.parity false)) w⟩))
    (hf : X.ev f = .own t (t, 16 + o0 t.2) 0 (.fence .tcAfter))
    (hi : X.ev i = .own t (t, 17 + o0 t.2) 0 (.issue .tcLd))
    (hy : X.ev y = .unit i ⟨[ly], .read .weak (.feed .tmem) v⟩) (hly : ∃ c ln col, ly = .cell c ln col) :
    X.Cause x y := by
  classical
  have hci := init_cause hA hx hd h hi0 h00
  have hro : X.ro = fun a b => a.1 = b.1 ∧ a.2 < b.2 := by obtain ⟨-, -, -, -, hro, -⟩ := hx; exact hro
  have htm : ∀ l, (∃ c ln col, l = Loc.cell c ln col) → X.space l = .tmem := by
    rintro l ⟨c, ln, col, rfl⟩
    rw [hx.space]
    rfl
  refine mb_rep_after_fence h (A := {sg}) (c := c1) ?_ hi0 hci ?_ ?_ (by simp [c1]) (Finset.mem_singleton_self sg)
    (by simp [Exec.rel, Exec.acc?, hsg, Access.signal, Op.rel]) ?_ hq
    (fun l => by simp [Exec.In, Exec.fp, hq, hi0, Ev.fp]) (by simp [Exec.acq, Exec.acc?, hq, Op.mapR, Op.acq])
    (Prog.po_own hro hq hf (.inl (by omega))) hf (Prog.po_own hro hf hi (.inl (by omega)))
    (by simp [Exec.tcgen05, hi, AsyncOp.tcgen05, AsyncOp.committed]) ⟨Exec.obj_unit hy, by simp [Exec.issueOf, hy]⟩ (fun hxy => by subst hxy; rw [hy] at hxw; simp at hxw)
    (proxy_tmem (l := lx) (by simpa [Exec.fp, hxw] using hlx) (htm lx hcell)
      (by simp [Exec.operand?, Exec.acc?, hxw, Op.operand?]))
    (proxy_tmem (l := ly) (by simp [Exec.fp, hy]) (htm ly hly)
      (by simp [Exec.operand?, Exec.acc?, hy, Op.operand?]))
  · -- `full`'s writes: the init and the commit's arrive-on
    intro w' hw' ⟨l, hlw, hl0⟩
    by_cases hwi : X.IsInit w'
    · exact .inl hwi
    have hl8 : l ∈ full8 := by simpa [Exec.In, Exec.fp, hi0, Ev.fp] using hl0
    rcases full_writer hA hx hw' hwi hlw hl8 with ⟨t', ht', hw''⟩ | ⟨t', i', x', v'', ht', hi', hw''⟩
    · obtain rfl : t' = t0 := KLaunch.line_th_eq (by omega)
      refine .inr (.inl (own_unique hA (fun _ => .refl) hx hw'' hi0 (hx.upTo.own_lt hw'') 0 fun jj z hz _ => ?_))
      simp only [Shape, Shape0, Shape1, SyncEv, BarEv, o0, h00, ↓reduceIte] at hz
      cases_type* Or And Exists <;> omega
    · obtain rfl : t' = t32 := KLaunch.line_th_eq (by omega)
      have hic' : i' = ic := own_unique hA (fun _ => .refl) hx hi' hic (hx.upTo.own_lt hi') 0 fun jj z hz _ => by
        simp only [Shape, Shape0, Shape1, SyncEv, BarEv, o0, o32, h32, ↓reduceIte] at hz
        cases_type* Or And Exists <;> omega
      subst hic'
      exact .inr (.inr (Finset.mem_singleton.2 (commit_unique hA hx hw'' hsg hic h32)))
  · -- the arrive-on's update of the object
    intro a' ha'
    rw [Finset.mem_singleton] at ha'
    subst ha'
    refine ⟨by simp [Exec.Reads, Exec.acc?, hsg, Access.signal, Op.reads],
      by simp [Exec.Writes, Exec.acc?, hsg, Access.signal, Op.writes], (fun ⟨_, _, h⟩ => by rw [hsg] at h; cases h),
      fun l => by simp [Exec.In, Exec.fp, hsg, hi0, Access.signal, Ev.fp],
      by simp [Exec.wv, Exec.rv, Exec.acc?, hsg, Access.signal, Upd.eval, Op.rv?]⟩
  · -- morally strong with every reader of `full`
    intro a' ha' b hb hbl hbi
    rw [Finset.mem_singleton] at ha'
    subst ha'
    have hl0 : X.In b (.byte "full" (some (0, none)) 0) :=
      (hbl _).2 (by simp [Exec.In, Exec.fp, hi0, Ev.fp, full8])
    obtain ⟨hsb, hpb, hfb⟩ := full_reader hA hx hd hb hbi hl0 (by simp [full8])
    have hfs : X.fp a' = full8 := by simp [Exec.fp, hsg, Access.signal]
    refine MorallyStrong.of_strong (by simp [Exec.strong, Exec.scope?, Exec.acc?, hsg, Access.signal, Op.scope?])
      hsb ((cta_full hA hx hfs fun ⟨_, _, h⟩ => by rw [hsg] at h; cases h).trans (cta_full hA hx hfb hbi).symm)
      (by rw [hpb]; simp [Exec.proxy, hsg, Access.signal, Op.operand?, Op.obj, Upd.obj]) (hfs.trans hfb.symm)
  · -- the commit reports the multiply
    exact commit_reports (c := .mma a (128, 8)) ⟨by simp [Exec.issueOf, hxw], by simp [Exec.asyncOp, hj]⟩
      (Exec.obj_unit hxw) rfl (Prog.po_own hro hj hic (.inl (by norm_num))) (by simp [Exec.asyncOp, hic]) hsg

/-- **A lane's read of a cell the multiply wrote reads that write** (`Exec.rf_between`): the write is caused before
the read (`handoff`); every other write of the cell is the grant, caused before the write (`grant_cause`), or the free,
caused after the read (`free_cause`), the multiply's unit writing once (`mma_write_unique`). -/
theorem lane_rf (hd : decodeKernelText text = .ok d) (h : X.Admitted) {i0 : E} {t0 : Th fill out}
    (hi0 : X.ev i0 = .own t0 (t0, 12) 0 (.acc ⟨full8, .fresh c1⟩)) (h00 : (t0.2 : Nat) = 0)
    {t32 : Th fill out} (h32 : (t32.2 : Nat) = 32) {j x ic sg : E} {a : Nat} {ds : List Loc} {l : Loc} {n : Nat}
    {v' : Val} (hj : X.ev j = .own t32 (t32, 15) 0 (.issue (.mma a (128, 8))))
    (hxw : X.ev x = .unit j ⟨ds, .write .weak n⟩) (hl : l ∈ ds) (hcell : ∃ c ln col, l = .cell c ln col)
    (hic : X.ev ic = .own t32 (t32, 16) 0 (.issue .commit)) (hsg : X.ev sg = .unit ic (.signal full8 (.mb 1 0) v'))
    {t : Th fill out} (ht : (t.2 : Nat) < 32) {q f i y : E} {w v : Val}
    (hq : X.ev q = .own t (t, 15 + o0 t.2) 1 (.acc ⟨full8, .read (.strong .acquire .cta) (.wait (.parity false)) w⟩))
    (hf : X.ev f = .own t (t, 16 + o0 t.2) 0 (.fence .tcAfter))
    (hi : X.ev i = .own t (t, 17 + o0 t.2) 0 (.issue .tcLd))
    (hy : X.ev y = .unit i ⟨[l], .read .weak (.feed .tmem) v⟩) :
    X.rf x l y := by
  have hxy := handoff hA hx hd h hi0 h00 h32 hj hxw hl hcell hic hsg hq hf hi hy hcell
  refine Exec.rf_between h (by simp [Exec.Reads, Exec.acc?, hy, Op.reads]) (by simp [Exec.In, Exec.fp, hy])
    (fun ⟨_, _, h'⟩ => by rw [hy] at h'; cases h') (fun ⟨_, _, _, _, _, h'⟩ => by rw [hy] at h'; cases h')
    (by simp [Exec.Writes, Exec.acc?, hxw, Op.writes]) (by simpa [Exec.In, Exec.fp, hxw] using hl)
    (fun ⟨_, _, h'⟩ => by rw [hxw] at h'; cases h') (fun he => by subst he; rw [hxw] at hy; cases hy) hxy ?_
  intro w' hw' hwl hwi hne
  obtain ⟨c, ln, col, rfl⟩ := hcell
  rcases cell_writer hA hx hw' hwi hwl with ⟨tg, b, cs, u, htg, -, hgw⟩ | ⟨tf, a', cs, u, htf, -, hfw⟩ |
    ⟨tm, im, xm, am, rd, ds', vs, ws, htm, him, -, -, hmw⟩
  · exact .inl (grant_cause hA hx hd h hgw htg h32 hj hxw hl ⟨_, _, _, rfl⟩)
  · exact .inr (free_cause hA hx hd h ht hi hy ⟨_, _, _, rfl⟩ htf hfw)
  · obtain rfl : tm = t32 := KLaunch.line_th_eq (by omega)
    obtain rfl : im = j := own_unique hA (fun _ => .refl) hx him hj (hx.upTo.own_lt him) 0 fun jj z hz _ => by
      simp only [Shape, Shape0, Shape1, SyncEv, BarEv, o32, h32, ↓reduceIte] at hz
      cases_type* Or And Exists <;> omega
    exact absurd (mma_write_unique hA hx hj hmw hxw hw' (by simp [Exec.Writes, Exec.acc?, hxw, Op.writes])) hne

end Exec

/-! ## What the multiply computes -/

/-- An operand row or column read from a block whose every word is `w`: its sixteen `f16` elements, `w`'s low and high
halves in turn (element `k` of a row is the pair `k mod 8` of its sixteen bytes, `MmaHandoff`'s descriptors; what
`Mma.outs` cuts from the reads, `MmaHandoff.row_elts`). -/
def elts (w : Nat) : { xs : List Nat // xs.length = (xOf 0).kind.k } :=
  ⟨(List.range 16).map fun k => w / 2 ^ (16 * (k % 2)) % 2 ^ 16, Numerics.operand_length⟩

/-- **The value `output` is to give each lane's word**: the multiply's arithmetic on the B300 (`Env.arch` 103,
`KLaunch`'s; `Mma.arith`, MMA-Sim's `f16` products summed in `f32`, D15) of an A row and a B column both `elts w`, with
no accumulator; the inner `none` where it gives no number. The address is not an argument (`arith_xOf`). -/
def dot (w : Nat) : Option (Option Nat) := ((xOf 0).arith 103).map fun f => f [] [] (elts w) (elts w) 0

/-- The multiply's arithmetic does not read D's address. -/
theorem arith_xOf (a arch : Nat) : (xOf a).arith arch = (xOf 0).arith arch := rfl

/-- A zero fill gives +0.0, the state number 0. -/
theorem dot_zero : dot 0 = some (some 0) := by native_decide

/-- The litmus file's fill, two `f16` 1.0 (`0x3C003C00`), gives 16.0 (`0x41800000`): sixteen products of 1.0. -/
theorem dot_one : dot 0x3C003C00 = some (some 0x41800000) := by native_decide

#print axioms shape
#print axioms th_full
#print axioms bounded
#print axioms bar_word
#print axioms init_cause
#print axioms grant_cause
#print axioms free_cause
#print axioms mma_write_unique
#print axioms handoff
#print axioms lane_rf
#print axioms dot_zero
#print axioms dot_one

end Lachesis.MmaHandoff
