import Kernels.SparseAttention.ShieldOff
import Proofs.Kit.Warp.Footprint
import Proofs.Kit.Copy

/-! # Locating accesses away from the scheduler

Adapted from FA4Causal.KeepAcc. A failed instruction can perform the
ordinary accesses with any missing registers filled in. The operands
that determine the addresses are already present. -/

namespace Lachesis.SparseAttention.Shield
open Front Flow

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {s z : State} {r : Rec}

def Addressed (p : Nat) (e : Env Reg Loc) (s : State) : Prop :=
  ∀ {a f}, addrs p a f = true → ∃ y, s.val e a = some y ∧ f y = true

theorem addressed (h : Setup k d) {p : Nat} {s' : State}
    (hk : Known p t.2.val s.regs) (hz : (zone p).has t.2.val = true)
    (hf : ∀ a v, s.regs a = some v → s'.regs a = some v) :
    Addressed p (env k d t) s' := by
  intro a f ha
  obtain ⟨y,hy,he⟩ := addrs_at h hk hz ha
  refine ⟨y,?_,he⟩
  cases a with
  | imm | shared => exact hy
  | reg a => exact hf a y hy
  | disp a w j =>
    cases hr : s.regs a with
    | none => simp [TState.val,hr] at hy
    | some v => simpa [TState.val,hr,hf a v hr] using hy

theorem no_pair (h : Setup k d) : (env k d t).pair = none := by
  change (if d.paired = true then some (pairOf k.clusters t.1) else none) = none
  rw [h.program]; rfl

theorem alloc_eq (h : Setup k d) : (env k d t).alloc = some (.alloc t.1 1) := by
  change some (if d.paired = true then Loc.alloc (evenCta k.clusters t.1) 2 else .alloc t.1 1) = _
  rw [h.program]; rfl

theorem sides_eq (h : Setup k d) : (env k d t).sides = some [.own] := by
  unfold Env.sides
  rw [no_pair h]

theorem sm_eq (c p : Nat) : sm c p = .byte smem (some (c,none)) p := rfl

theorem Clear.fail {r : Rec} (h : Clear r) : Clear r.fail := ⟨fun st hst a ha => by
    rcases List.mem_append.1 (show st ∈ r.own ++ [[.fail]] from hst) with h1 | h1
    · exact h.own st h1 a ha
    · obtain rfl := List.mem_singleton.1 h1; simp at ha, h.unit⟩
theorem Clear.nil : Clear ⟨[], []⟩ := ⟨by simp, by simp⟩
/-! ## Locations -/

/-- A place that is neither shared memory nor a barrier. -/
def Else (l : Loc) : Prop := (∀ c p, l ≠ sm c p) ∧ ∀ c b, l ≠ .bar c b

theorem Else.mild {l : Loc} {wr : Bool} (h : Else l) : Mild l wr :=
  ⟨fun c p e => (h.1 c p e).elim,fun c => h.2 c _⟩
theorem Else.mildU {l : Loc} {wr : Bool} (h : Else l) : MildU l wr :=
  ⟨h.2,fun _ c p e => (h.1 c p e).elim⟩
theorem Else.of {l : Loc} (h1 : ∀ v c b, l ≠ .byte v (some (c, none)) b) (h2 : ∀ c b, l ≠ .bar c b) : Else l := ⟨fun c p => by rw [sm_eq]; exact h1 _ _ _, h2⟩

theorem heap_else (h : Setup k d) {al n : Nat} {l : Loc} (hl : (env k d t).locate (.sp .global) al n = some l) : Else l := by
  rw [h.global] at hl
  obtain ⟨_, _, -, -, -, rfl⟩ := allocLoc_byte hl
  exact .of nofun nofun
theorem tmem_else {al n : Nat} {l : Loc} (hl : (env k d t).locate (.sp .tmem) al n = some l) : Else l := by
  change (d.vars k.dyn).locateIn (k.clusters) t.1 t.2 (.sp .tmem) al n = some l at hl
  simp only [Vars.locateIn] at hl; split at hl
  · cases hl; exact .of nofun nofun
  · cases hl
theorem param_else (h : Setup k d) {al n : Nat} {l : Loc} (hl : (env k d t).locate (.sp .param) al n = some l) : Else l := by
  change (d.vars k.dyn).locateIn (k.clusters) t.1 t.2 (.sp .param) al n = some l at hl
  simp only [Vars.locateIn] at hl
  rw [d.vars_locate _ (by decide), Vars.locate, show d.V.vars.filter (·.space == .param) = _ from h.params] at hl
  obtain ⟨v, hv, hl⟩ := List.exists_of_findSome?_eq_some hl
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hv
  have hj' : j < 2 := (List.getElem?_eq_some_iff.1 hj).1
  obtain ⟨-, -, hs, -⟩ := par_shape j hj' v hj
  split at hl
  · simp only [hs, Option.some.injEq] at hl; subst hl; exact .of (by intros; simp) (by intros; simp)
  · cases hl
theorem shared_byte (h : Setup k d) {w : Win} (hw : w = .sp .shared ∨ w = .cluster) {al n : Nat} {l : Loc} (hl : (env k d t).locate w al n = some l) : ∃ c p, l = sm c p := by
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


theorem off_at (h : Setup k d) {w : Win} (hw : w = .sp .shared ∨ w = .cluster)
    {len A j : Nat} (ho : off len A = true) (hj : j < len) {l : Loc}
    (hl : (env k d t).locate w 1 (A + j) = some l) :
    ∀ wr, Mild l wr ∧ MildU l wr := by
  simp only [off,Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq] at ho
  have e : A + j = adr (A + j - 1024) := by unfold adr; omega
  rw [e,h.own t hw (by unfold smBytes; omega) (Nat.mod_one _) (Nat.mod_one _)] at hl
  cases hl
  have one (c p : Nat) (he : sm t.1 (A+j-1024) = sm c p) :
      ¬Protected p ∧ ¬(229648 ≤ p ∧ p < 229652) := by
    unfold sm at he
    cases he
    unfold Protected
    omega
  exact fun _ => ⟨⟨fun c p he => ⟨(one c p he).1,fun _ => (one c p he).2⟩,
    fun _ => by rw [sm_eq]; nofun⟩,⟨fun _ _ => by rw [sm_eq]; nofun,fun _ => one⟩⟩

theorem bytes_at {ev : Env Reg Loc} {w : Win} {al n A : Nat} {ls : List Loc} (hl : ev.bytes w al n A = some ls) : ∀ l ∈ ls, ∃ j < n, ev.locate w 1 (A + j) = some l := fun l hm => by
  simp only [Env.bytes, Option.bind_eq_bind, Option.bind_eq_some_iff] at hl
  obtain ⟨_, -, hl⟩ := hl
  obtain ⟨j, hj, hl⟩ := mapM_mem hl l hm
  exact ⟨j, List.mem_range.1 hj, hl⟩
theorem elems_at {ev : Env Reg Loc} {w : Win} {n m A : Nat} {ls : List (List Loc)} (hl : ev.elems w n m A = some ls) : ∀ fp ∈ ls, ∀ l ∈ fp, ∃ j < n * m, ev.locate w 1 (A + j) = some l := fun fp hf l hm => by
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

theorem clear_fp {ev : Env Reg Loc} {i : Instr Reg} (hm : ∀ μ m, Else (ev.meet μ m)) (hP : ∀ wr l, Warp.Placed ev i wr l → Mild l wr ∧ MildU l wr) (hf : Warp.Fp (Warp.Placed ev i) ev s (i.maskAt ev s) r) : Clear r := by
  obtain ⟨h1, pre, sync, post, h2, h3, h4, h5⟩ := hf
  have bes {sy la : Bool} {a : Access Loc Empty .thread} (hb : Warp.Beside (Warp.Placed ev i) ev s (i.maskAt ev s) sy la (.acc a)) : ∀ l ∈ a.fp, Mild l a.op.writes := fun l hl => by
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

theorem easy_clear (h : Setup k d) {i : Instr Reg} (hi : easy i = true) {told : Told} {pick : Pick} (hs : Instr.step (env k d t) s told pick i = some (r, z)) : Clear r := by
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

end Lachesis.SparseAttention.Shield
