import Kernels.FA4Causal.KeepStep
import Kernels.FA4Causal.RulesCopy
import Kernels.FA4Causal.TableDefs
import Proofs.Kit.Warp.Footprint

/-! # Where a line's accesses lie, whatever the registers hold that the table does not know -/

namespace Lachesis.FA4Causal
open Front Flow

variable {k : KLaunch} {d : KDecoded} {q : Call} {t : Thread k} {s z : State} {r : Rec}

/-- An access of the thread that misses the scheduler's words, the handle (if it writes) and barriers 0 and 2. -/
def Mild (c : Nat) (l : Loc) (wr : Bool) : Prop := (∀ p, l = sm c p → ¬(2336 ≤ p ∧ p < 2368) ∧ (wr = true → ¬(280 ≤ p ∧ p < 284))) ∧ l ≠ .bar c 0 ∧ l ≠ .bar c 2
/-- No barrier, and, where it writes, neither the scheduler's words nor the handle. -/
def MildU (c : Nat) (l : Loc) (wr : Bool) : Prop := (∀ b, l ≠ .bar c b) ∧ (wr = true → ∀ p, l = sm c p → ¬(2336 ≤ p ∧ p < 2368) ∧ ¬(280 ≤ p ∧ p < 284))
/-- A record all of whose accesses are so. -/
structure Clear (c : Nat) (r : Rec) : Prop where
  own : ∀ st ∈ r.own, ∀ a, Ev.acc a ∈ st → ∀ l ∈ a.fp, Mild c l a.op.writes
  unit : ∀ u ∈ r.unit, ∀ a ∈ u, ∀ l ∈ a.fp, MildU c l a.op.writes

theorem Clear.fail {c : Nat} {r : Rec} (h : Clear c r) : Clear c r.fail := ⟨fun st hst a ha => by
    rcases List.mem_append.1 (show st ∈ r.own ++ [[.fail]] from hst) with h1 | h1
    · exact h.own st h1 a ha
    · obtain rfl := List.mem_singleton.1 h1; simp at ha, h.unit⟩
theorem Clear.nil {c : Nat} : Clear c ⟨[], []⟩ := ⟨by simp, by simp⟩
theorem Clear.touches {c : Nat} {r : Rec} (h : Clear c r) : ¬Touches c r := by
  rintro (⟨st, hst, a, ha, l, hl, ⟨p, h1, h2, rfl⟩ | rfl⟩ | ⟨u, hu, a, ha, hw, l, hl, ⟨p, h1, h2, rfl⟩ | rfl⟩)
  · exact ((h.own st hst a ha _ hl).1 p rfl).1 ⟨h1, h2⟩
  · exact (h.own st hst a ha _ hl).2.1 rfl
  · exact ((h.unit u hu a ha _ hl).2 hw p rfl).1 ⟨h1, h2⟩
  · exact (h.unit u hu a ha _ hl).1 0 rfl
theorem Clear.bar2 {c : Nat} {r : Rec} (h : Clear c r) : ¬AtBar c 2 r := fun ⟨st, hst, a, ha, hl⟩ => (h.own st hst a ha _ hl).2.2 rfl

/-! ## Locations -/

/-- A place that is neither shared memory nor a barrier. -/
def Else (l : Loc) : Prop := (∀ c p, l ≠ sm c p) ∧ ∀ c b, l ≠ .bar c b
theorem Else.mild {c : Nat} {l : Loc} {wr : Bool} (h : Else l) : Mild c l wr := ⟨fun p e => (h.1 _ _ e).elim, h.2 _ _, h.2 _ _⟩
theorem Else.mildU {c : Nat} {l : Loc} {wr : Bool} (h : Else l) : MildU c l wr := ⟨fun _ => h.2 _ _, fun _ p e => (h.1 _ _ e).elim⟩
theorem Else.of {l : Loc} (h1 : ∀ v c b, l ≠ .byte v (some (c, none)) b) (h2 : ∀ c b, l ≠ .bar c b) : Else l := ⟨fun c p => by rw [sm_eq]; exact h1 _ _ _, h2⟩

theorem heap_else (h : Setup k d q) {al n : Nat} {l : Loc} (hl : (env k d t).locate (.sp .global) al n = some l) : Else l := by
  rw [h.global] at hl
  obtain ⟨_, _, -, -, -, rfl⟩ := allocLoc_byte hl
  exact .of nofun nofun
theorem tmem_else {al n : Nat} {l : Loc} (hl : (env k d t).locate (.sp .tmem) al n = some l) : Else l := by
  change (d.vars k.dyn).locateIn (k.clusters) t.1 t.2 (.sp .tmem) al n = some l at hl
  simp only [Vars.locateIn] at hl; split at hl
  · cases hl; exact .of nofun nofun
  · cases hl
theorem param_else (h : Setup k d q) {al n : Nat} {l : Loc} (hl : (env k d t).locate (.sp .param) al n = some l) : Else l := by
  change (d.vars k.dyn).locateIn (k.clusters) t.1 t.2 (.sp .param) al n = some l at hl
  simp only [Vars.locateIn] at hl
  rw [d.vars_locate _ (by decide), Vars.locate, show d.V.vars.filter (·.space == .param) = _ from h.params] at hl
  obtain ⟨v, hv, hl⟩ := List.exists_of_findSome?_eq_some hl
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hv
  have hj' : j < 30 := (List.getElem?_eq_some_iff.1 hj).1
  obtain ⟨-, -, hs, -⟩ := par_shape j hj' v hj
  split at hl
  · simp only [hs, Option.some.injEq] at hl; subst hl; exact .of (by intros; simp) (by intros; simp)
  · cases hl
theorem shared_byte (h : Setup k d q) {w : Win} (hw : w = .sp .shared ∨ w = .cluster) {al n : Nat} {l : Loc} (hl : (env k d t).locate w al n = some l) : ∃ c p, l = sm c p := by
  have sh {c u n} (hl : (d.vars k.dyn).locate c u .shared al n = some l) : ∃ c p, l = sm c p := by
    rw [Vars.locate, h.sharedVars, List.findSome?_singleton] at hl
    split at hl
    · cases hl; exact ⟨_, _, (sm_eq _ _).symm⟩
    · cases hl
  rcases hw with rfl | rfl
  · change (d.vars k.dyn).locateIn (k.clusters) t.1 t.2 (.sp .shared) al n = some l at hl
    simp only [Vars.locateIn] at hl; split at hl
    · exact sh hl
    · cases hl
  · change (d.vars k.dyn).locateIn (k.clusters) t.1 t.2 .cluster al n = some l at hl
    simp only [Vars.locateIn] at hl; split at hl
    · exact sh hl
    · cases hl

/-- `len` bytes from address `A` on lie in the block's shared memory, off the scheduler's words, and off the handle if `wr`. -/
def off (wr : Bool) (len A : Nat) : Bool := Nat.ble 1024 A && Nat.ble (A + len) 233472 && (Nat.ble (A + len) 3360 || Nat.ble 3392 A) && (!wr || Nat.ble (A + len) 1304 || Nat.ble 1308 A)
theorem off_at (h : Setup k d q) {w : Win} (hw : w = .sp .shared ∨ w = .cluster) {wr : Bool} {len A j : Nat} (ho : off wr len A = true) (hj : j < len) {l : Loc} (hl : (env k d t).locate w 1 (A + j) = some l) :
    ∃ p, l = sm t.1 p ∧ ¬(2336 ≤ p ∧ p < 2368) ∧ (wr = true → ¬(280 ≤ p ∧ p < 284)) := by
  simp only [off, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Bool.not_eq_true'] at ho
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := ho
  have hs : smBytes = 232448 := rfl
  have e : A + j = adr (A + j - 1024) := by rw [adr_eq]; omega
  rw [e, h.own t hw (by omega) (Nat.mod_one _) (Nat.mod_one _)] at hl
  refine ⟨_, (Option.some.inj hl).symm, by omega, fun hw => ?_⟩
  rw [hw] at h4
  rcases h4 with (h4 | h4) | h4
  · cases h4
  · omega
  · omega
theorem mild_of {c p : Nat} {wr : Bool} (h : ¬(2336 ≤ p ∧ p < 2368)) (h' : wr = true → ¬(280 ≤ p ∧ p < 284)) : Mild c (sm c p) wr :=
  ⟨fun p' e => by obtain rfl := sm_inj e; exact ⟨h, h'⟩, by rw [sm_eq]; nofun, by rw [sm_eq]; nofun⟩
theorem mildU_of {c p : Nat} {wr : Bool} (h : ¬(2336 ≤ p ∧ p < 2368)) (h' : wr = true → ¬(280 ≤ p ∧ p < 284)) : MildU c (sm c p) wr :=
  ⟨fun b => by rw [sm_eq]; nofun, fun hw p' e => by obtain rfl := sm_inj e; exact ⟨h, h' hw⟩⟩

theorem bytes_at {ev : Env Reg Loc} {w : Win} {al n A : Nat} {ls : Fp} (hl : ev.bytes w al n A = some ls) : ∀ l ∈ ls, ∃ j < n, ev.locate w 1 (A + j) = some l := fun l hm => by
  simp only [Env.bytes, Option.bind_eq_bind, Option.bind_eq_some_iff] at hl
  obtain ⟨_, -, hl⟩ := hl
  obtain ⟨j, hj, hl⟩ := mapM_mem hl l hm
  exact ⟨j, List.mem_range.1 hj, hl⟩
theorem elems_at {ev : Env Reg Loc} {w : Win} {n m A : Nat} {ls : List Fp} (hl : ev.elems w n m A = some ls) : ∀ fp ∈ ls, ∀ l ∈ fp, ∃ j < n * m, ev.locate w 1 (A + j) = some l := fun fp hf l hm => by
  simp only [Env.elems, Option.bind_eq_bind, Option.bind_eq_some_iff] at hl
  obtain ⟨_, -, hl⟩ := hl
  obtain ⟨i, hi, hl⟩ := mapM_mem hl fp hf
  obtain ⟨j, hj, hl⟩ := mapM_mem hl l hm
  rw [List.mem_range] at hi hj
  refine ⟨i * n + j, ?_, by rw [← Nat.add_assoc]; exact hl⟩
  have := Nat.mul_le_mul_right n (show i + 1 ≤ m from hi)
  rw [Nat.add_one_mul] at this
  rw [Nat.mul_comm n m]; omega

/-! ## Lines without a shared address -/

/-- The thread's environment without shared memory and without barriers. -/
def bare (ev : Env Reg Loc) : Env Reg Loc := { ev with locate := fun w al n => match w with | .sp .tmem | .sp .param | .sp .global => ev.locate w al n | _ => none, bar := fun _ => .alloc 0 1 }
/-- The instructions that ask nothing of either. -/
def easy : Instr Reg → Bool
  | .ld .weak (.sp .param) .. | .st .weak (.sp .global) .. | .alu .. | .approx .. | .unpack .. | .bra .. | .elect .. | .fence .. | .tcLd .. | .tcSt .. | .clcQuery .. | .shfl .. | .policy .. | .tcWait ..
  | .mapa .. | .setmaxnreg | .barWarp .. | .groupCommit .. | .asyncWait .. | .vote .. | .exit | .relinquish | .dealloc .. => true
  | _ => false
set_option maxHeartbeats 1000000 in
theorem step_bare {ev : Env Reg Loc} {i : Instr Reg} (hi : easy i = true) {told : Told} {pick : Pick} : Instr.step (bare ev) s told pick i = Instr.step ev s told pick i := by
  cases i
  case ld sem w _ _ _ =>
    cases sem <;> first | (cases hi; done) | skip
    cases w with
    | sp u => cases u <;> first | (cases hi; done) | rfl
    | _ => first | (cases hi; done) | rfl
  case st sem w _ _ _ =>
    cases sem <;> first | (cases hi; done) | skip
    cases w with
    | sp u => cases u <;> first | (cases hi; done) | rfl
    | _ => first | (cases hi; done) | rfl
  all_goals first | (cases hi; done) | rfl

theorem clear_fp {ev : Env Reg Loc} {i : Instr Reg} {c : Nat} (hm : ∀ μ m, Else (ev.meet μ m)) (hP : ∀ wr l, Warp.Placed ev i wr l → Mild c l wr ∧ MildU c l wr) (hf : Warp.Fp (Warp.Placed ev i) ev s (i.maskAt ev s) r) : Clear c r := by
  obtain ⟨h1, pre, sync, post, h2, h3, h4, h5⟩ := hf
  have bes {sy la : Bool} {a : Access Loc Empty .thread} (hb : Warp.Beside (Warp.Placed ev i) ev s (i.maskAt ev s) sy la (.acc a)) : ∀ l ∈ a.fp, Mild c l a.op.writes := fun l hl => by
    rcases hb with hb | ⟨-, -, hb, -⟩
    · exact (hP _ _ (hb l hl)).1
    · rw [hb] at hl; obtain rfl := List.mem_singleton.1 hl; exact (hm _ _).mild
  refine ⟨fun st hst a ha l hl => ?_, fun u hu a ha l hl => (hP _ _ (h1 u hu a ha l hl)).2⟩
  rw [h2] at hst
  rcases List.mem_append.1 hst with hst | hst
  · rcases List.mem_append.1 hst with hst | hst
    · exact bes (h4 st hst _ ha) l hl
    · rcases h3 with rfl | ⟨x, o, told, rfl⟩
      · cases hst
      · have : l = ev.meet (i.maskAt ev s) s.meets := by
          simp only [syncEvs, List.mem_cons, List.not_mem_nil, or_false] at hst
          rcases hst with rfl | rfl <;> simp [meetEv] at ha <;> subst ha <;> simpa using hl
        rw [this]; exact (hm _ _).mild
  · exact bes (h5 st hst _ ha) l hl

theorem meet_else (μ m : Nat) : Else ((env k d t).meet μ m) := by change Else (.meet _ _ _ _); exact .of nofun nofun

theorem easy_clear (h : Setup k d q) {i : Instr Reg} (hi : easy i = true) {told : Told} {pick : Pick} (hs : Instr.step (env k d t) s told pick i = some (r, z)) : Clear t.1 r := by
  rw [← step_bare hi] at hs
  refine clear_fp (ev := bare (env k d t)) (fun μ m => meet_else (k := k) (d := d) (t := t) μ m) (fun wr l hl => ?_) (Warp.instr_fp (show (bare (env k d t)).pair = none from no_pair h) hs)
  have : Else l := by
    rcases hl with ⟨w, al, n, hl, -⟩ | ⟨b, rfl⟩ | ⟨m, rfl⟩ | hl | hl
    · simp only [bare] at hl
      split at hl
      · exact tmem_else hl
      · exact param_else h hl
      · exact heap_else h hl
      · cases hl
    · exact .of nofun nofun
    · change Else (.cround _ _); exact .of nofun nofun
    · rw [show (bare (env k d t)).alloc = (env k d t).alloc from rfl, alloc_eq h] at hl; cases hl; exact .of nofun nofun
    · change some (Loc.wg _ _) = _ at hl; cases hl; exact .of nofun nofun
  exact ⟨this.mild, this.mildU⟩
end Lachesis.FA4Causal
