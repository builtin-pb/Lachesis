import Proofs.Kit.Gen
import Proofs.Kit.StepFacts

/-!
# When safety gives a run

A hand-built program chooses its own register type, locations, lane assignment,
code and initial values. A step alone cannot check that two lanes' views of
a meeting agree, or that a read can assemble a number from its writes.
`Fit` gives these hypotheses on the program. There is no execution in them.

One check uses paths through the code. A CTA barrier count may come from
registers. We compare counts between lanes on individual thread runs,
without requiring a joint run or checking the memory model.

For tiled decoded launches see `fit_of_tiled` and its one-CTA corollary
`fit_of_decoded`. With immediate counts, `counts_of_immediate` discharges
the check by inspecting the code. `Tests/PairRoom.lean` checks the rule
for grants at a stop.
-/

namespace Lachesis

variable {Th Cta Clu L R : Type}

section Statements

variable [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu] [DecidableEq L] [DecidableEq R]
  [Inhabited Cta] [Inhabited Clu] [Inhabited L] (P : Prog Th Cta Clu L R)

/-- Complete runs of the threads with an admitted execution. -/
def Realizable : Prop :=
  ∃ runs, P.Complete runs ∧ P.Runs runs ∧
    ∃ (E : Type) (G : Exec (ids Th Cta Clu L) E), P.Executes runs G ∧ G.Admitted

/-- Complete runs with a step-by-step execution. Each read takes the
last write to each of its locations in the order given by the rank. -/
def Exist.SerialRealizable : Prop :=
  ∃ runs, P.Complete runs ∧ P.Runs runs ∧
    ∃ (E : Type) (G : Exec (ids Th Cta Clu L) E) (rk : E → Nat), P.Executes runs G ∧ Gen.Seq G rk

end Statements

namespace Exist

/-- A line with neither a rendezvous nor a polling loop. -/
def independent (i : Instr R) : Bool :=
  i.mask.isNone && match i with
    | .waitLoop .. | .spin .. | .casSpin .. => false
    | _ => true

variable (P : Prog Th Cta Clu L R)

/-- Lanes at the same meeting number in one warp share a word. -/
def Warp (t u : Th) : Prop :=
  P.cta t = P.cta u ∧ (P.env t).tid / 32 = (P.env u).tid / 32

/-- A grant can name the issuing CTA's allocator and its peer's, even if
the program lists no threads of the peer. -/
def Allocator (l : L) : Prop :=
  ∃ t a, (P.env t).alloc = some a ∧
    (l = a ∨ ∃ p, (P.env t).pair = some p ∧ p.peer a = some l)

/-- Cluster waits test the word of the current round. -/
def Round (l : L) : Prop := ∃ t n, (P.env t).round n = l

/-- The byte through which the even CTA passes a base to the odd CTA. -/
def Hand (l : L) : Prop := ∃ t p, (P.env t).pair = some p ∧ p.hand = l

/-- The slices of a number must all use the same width in `Exec.Returns`. -/
def Uniform (fp : List L) : Prop :=
  ∃ k, ∀ l ∈ fp, (P.space l).bits = k

variable [DecidableEq R]

/-- A thread can reach the line with its guard true. -/
def Active (env : Env R L) (s : TState R) (g : Guard R) (i : Instr R) : Prop :=
  (∃ rs, Run env env.start rs s) ∧ env.code[s.pc]? = some (g,i) ∧ g.eval env s = some true

/-- A poll tests bytes, separate from a grant's cell writes. -/
def PollBytes (d : L → Space) (env : Env R L) (w : Win) (k : Nat) : Prop :=
  ∀ x fp, env.bytes w k k x = some fp → ∀ l ∈ fp, d l ≠ .tmem

/-- A poll has a location to wait on. A retrying CAS leaves the tested
bits unchanged on its first attempt, as required by the loop reader. -/
def PollLine (d : L → Space) (env : Env R L) : Instr R → Prop
  | .waitLoop .. => PollBytes d env (.sp .shared) 8
  | .spin _ w k .. => PollBytes d env w k ∧ 0 < k
  | .casSpin _ w k _ _ xs t sg x _ rep =>
    PollBytes d env w k ∧ 0 < k ∧ ∀ (s : TState R) ys b c n, xs.mapM (s.val env) = some ys →
      ys.map (· % 2 ^ (8 * k)) = [b,c] → s.val env x = some n →
      b = c ∨ (Cond.cmp t (8 * k) sg n rep).eval (.num b) = some true
  | _ => True

/-- The work of a retrying CAS cannot carry an object from outside an
overlapping mbarrier into it before that CAS returns. -/
def PollLayout : Prop :=
  ∀ t g sem w k d a xs cmp sg x p pos, (g, Instr.casSpin sem w k d a xs cmp sg x p pos) ∈ (P.env t).code →
    ∀ m fp, (P.env t).bytes w k k m = some fp →
      ∀ u n ls, (P.env u).mbar (.sp .shared) n = some ls → ∀ l ∈ ls, l ∈ fp → fp ⊆ ls

/-- Only the lanes joining this instance, on this visit, need to agree.
An omitted count is distinct from an explicit one of the same size. -/
def Counts : Prop :=
  ∀ t u j g b x f, Warp P t u → (P.env t).code[j]? = some (g, .bar b x f) →
    ∀ (s z : TState R) rs us, s.meets = z.meets → s.pc = j → s.pc = z.pc →
      Run (P.env t) (P.env t).start rs s → Run (P.env u) (P.env u).start us z →
      g.eval (P.env t) s = some true → g.eval (P.env u) z = some true →
      ∀ a a', s.val (P.env t) x = some a → z.val (P.env u) x = some a' →
        a % 2 ^ 32 = a' % 2 ^ 32

/-- No CTA barrier reduces: the serial run is built for `.sync` and `.arrive` alone (`BarForm.red` not yet covered). -/
def Syncs : Prop :=
  ∀ t g b n f, (g, Instr.bar b n f) ∈ (P.env t).code → f = .sync ∨ f = .arrive

/-- The kernel's tensor maps are those the launch places (`Env.tmap`), whose footprints the launch checks: no line
copies a map in memory (`tensormap.cp_fenceproxy`, whose leader writes before the meeting; not yet covered), and no
step a thread reaches reads one there. -/
def PlacedMaps : Prop :=
  (∀ t g a b, (g, Instr.cpFenceProxy a b) ∉ (P.env t).code) ∧
  ∀ t rs s r z, Run (P.env t) (P.env t).start rs s → Valid (P.env t) s r z →
    ∀ u ∈ r.unit, ∀ x ∈ u, ∀ b ok, x.op.operand? ≠ some (.map b ok)

/-- Launch and operand conditions under which safety gives a serial run. -/
structure Fit [Fintype Th] [DecidableEq Cta] [DecidableEq Clu] : Prop where
  /-- The participants determine the sizes and live lanes. The two
  allocator updates of a paired grant must use distinct words. -/
  launch : P.Launch
  /-- Answering a cancellation request with failure satisfies
  `Scheduled` without dropping a thread that has already run. -/
  fails : (∃ r, P.answer r = some none) ∨ ∀ t, (P.env t).NoCancel
  /-- Two simultaneous offers from one lane need not fit in `Met`'s one entry. -/
  places : ∀ t u, P.cta t = P.cta u → (P.env t).tid = (P.env u).tid → t = u
  /-- A location names just one instance, so later offers preserve earlier reads. -/
  meets : ∀ t u n m, (P.env t).meet n = (P.env u).meet m ↔ n = m ∧ Warp P t u
  /-- A lane could otherwise pass its wait before all offers are present. -/
  fresh : ∀ t n, P.init ((P.env t).meet n) = .arrived 0
  /-- At a common site the lanes perform one instruction and check the
  same matrix rows. They wait on one cluster round and one CTA word. -/
  shared : ∀ t u, Warp P t u →
    (P.env t).code = (P.env u).code ∧ (P.env t).matrixOk = (P.env u).matrixOk ∧
    (P.env t).round = (P.env u).round ∧ (P.env t).bar = (P.env u).bar
  /-- The phase starts empty. All users of a word must agree on the
  target for a barrier with an omitted count. -/
  barriers : ∀ t b, P.init ((P.env t).bar b) = .bar ⟨[], 0, (0, none), 0⟩ ∧
    ∀ u j, (P.env t).bar b = (P.env u).bar j → (P.env t).ctaSize = (P.env u).ctaSize
  /-- Contributions to different counts could split one warp between
  barrier phases, leaving only some lanes able to return. -/
  counts : Counts P
  /-- Warp and CTA arrivals leave cluster waits undisturbed.
  Addressed data cannot overwrite these counters or the allocators. -/
  words : (∀ t n, P.space ((P.env t).meet n) = .res ∧ ¬Round P ((P.env t).meet n)) ∧
    (∀ t b, P.space ((P.env t).bar b) = .res ∧ ¬Round P ((P.env t).bar b)) ∧
    ∀ l, Allocator P l ∨ Round P l → P.space l = .res
  /-- Addressed writes must leave the control words alone. The Tensor
  Memory window must select cells so a grant cannot change a poll byte. -/
  locate : ∀ t w n l, (P.env t).locate w 1 n = some l →
    P.space l ≠ .res ∧ (w = .sp .tmem → P.space l = .tmem)
  /-- Numeric reads take their slices at one width, even on a repeated address; a unit's, where it reads no map
  in memory. -/
  widths : ∀ t s r z, Valid (P.env t) s r z →
    (∀ a, Ev.acc a ∈ r.own.flatten → a.op.reads → Uniform P a.fp) ∧
    ((∀ u ∈ r.unit, ∀ x ∈ u, ∀ b ok, x.op.operand? ≠ some (.map b ok)) →
      ∀ a ∈ r.unit.flatten, a.op.reads → Uniform P a.fp)
  /-- A write cannot require two different values of the same byte; a unit's, where it reads no map in memory. -/
  nodup : ∀ t s r z, Valid (P.env t) s r z →
    (∀ a, Ev.acc a ∈ r.own.flatten → a.op.writes → a.fp.Nodup) ∧
    ((∀ u ∈ r.unit, ∀ x ∈ u, ∀ b ok, x.op.operand? ≠ some (.map b ok)) →
      ∀ a ∈ r.unit.flatten, a.op.writes → a.fp.Nodup)
  /-- A poll needs at least one byte to wait on. A failed first attempt
  must preserve the bytes tested by all numeric polls. -/
  polls : ∀ t g i, (g,i) ∈ (P.env t).code → PollLine P.space (P.env t) i
  /-- Every CTA barrier is a `.sync` or an `.arrive`. -/
  syncs : Syncs P
  /-- A retry preserves the possible sources of an mbarrier query. -/
  aligned : PollLayout P
  /-- Each allocator starts with a state on which a grant can ask
  for room. Cluster arrivals and waits have separate words. -/
  allocators : ∀ l, Allocator P l → (∃ v, P.init l = .tmem v) ∧ ¬Round P l
  /-- Choosing a free base has to pass the cell address guard as well.
  Both local and peer addresses must exist. -/
  cells : ∀ t a n g, (g, Instr.alloc a n) ∈ (P.env t).code →
    ∀ b k, b + k ≤ allocUnits →
      ∃ cs, (P.env t).span (unitCols * b) tmemLanes (unitCols * k) = some cs ∧
        ∀ p, (P.env t).pair = some p →
          (cs.mapM p.peer).isSome
  /-- Data stores must leave the hand-over byte to the two leaders. -/
  pairs : ∀ t p, (P.env t).pair = some p → P.space p.hand = .shared ∧
    ∀ u w n, (P.env u).locate w 1 n ≠ some p.hand
  /-- Every tile copy reads a map the launch places. -/
  maps : PlacedMaps P

namespace Fit

variable {P : Prog Th Cta Clu L R} [Fintype Th] [DecidableEq Cta] [DecidableEq Clu]
  (fit : Fit P)

include fit

/-- The warp's 32-bit slice of the warpgroup mask lists exactly its live lanes. -/
theorem lanes (t : Th) (q : Fin 32) :
    (P.env t).lanes.testBit q.val ↔ ∃ u, Warp P t u ∧ (P.env u).lane = q := by
  let k : Fin wgThreads := ⟨q.val + 32 * ((P.env t).tid % wgThreads / 32), by
    unfold wgThreads
    omega⟩
  simp only [Env.lanes,bits,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow,
    q.isLt,decide_true,Bool.true_and]
  rw [(fit.launch t).2.2.2 k]
  simp only [Warp,Env.lane,Fin.ext_iff,k,wgThreads]
  constructor
  · rintro ⟨u,cta,group,lane⟩
    exact ⟨u,⟨cta.symm,by omega⟩,by omega⟩
  · rintro ⟨u,⟨cta,warp⟩,lane⟩
    exact ⟨u,cta.symm,by omega,by omega⟩

theorem ctaSize (t : Th) : 0 < (P.env t).ctaSize ∧ (P.env t).ctaSize % 32 = 0 := by
  rw [(fit.launch t).1]
  refine ⟨Nat.mul_pos (by decide) (Finset.card_pos.mpr ?_),Nat.mul_mod_right _ _⟩
  exact ⟨_,Finset.mem_image.mpr ⟨t,by simp,rfl⟩⟩

theorem cluSize {t u : Th} (h : P.cta t = P.cta u) :
    (P.env t).cluSize = (P.env u).cluSize := by
  rw [(fit.launch t).2.1,(fit.launch u).2.1,h]

theorem peer_ne {t p a} (hp : (P.env t).pair = some p) (ha : (P.env t).alloc = some a) :
    p.peer a ≠ some a := by
  have h := (fit.launch t).2.2.1
  rw [hp,ha] at h
  exact h

end Fit
end Exist
end Lachesis
