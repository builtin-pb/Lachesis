import Kernels.MegaMoe.Dawn

/-! # The cluster barrier's rounds, and the lane that a warp elects -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {e : Env Nat Loc} {s s' : State} {r : Rec}

def isClu : Instr Nat → Bool | .cluArrive _ | .cluWait => true | _ => false

theorem foldl_clu {α : Type} (f : State → α → State) (hf : ∀ t a, (f t a).clu = t.clu) : ∀ (l : List α) (t : State), (l.foldl f t).clu = t.clu
  | [], _ => rfl
  | a :: l, t => (foldl_clu f hf l _).trans (hf t a)

theorem meet_clu {i : Instr Nat} {x : Nat} {ord : Bool} {told : Told} {pick : Pick} {rest : List (List (Ev Loc))} {so : Option State} {ok : Bool} (h : meetStep e s i x ord told pick rest so ok = some (r, s')) (hs : ∀ u, so = some u → u.clu = s.clu) : s'.clu = s.clu := by
  obtain ⟨_, -, -, h⟩ := meet_any h
  rw [← h]
  simp only
  split
  · cases so with
    | none => rfl
    | some u => exact hs u rfl
  · rfl

/-- The body of a loop leaves it. -/
theorem body_clu : ∀ {body : LoopBody Nat} {t t' : State}, runBody (TState.val e) t body = some t' → t'.clu = t.clu
  | [], _, _, h => by simp [runBody] at h; simp [h]
  | (o, d, srcs) :: b, t, t', h => by
    simp only [runBody, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, -, _, -, h⟩ := h
    exact body_clu (t := t.set d _) h

theorem iter_clu {t : State} {d : Nat} {body : LoopBody Nat} {x : Nat} : ((iter e t d body x).getD t).clu = t.clu := by
  cases h : iter e t d body x with
  | none => rfl
  | some u => have h9 := body_clu (show runBody (TState.val e) (t.set d x) body = some u from h); exact h9

/-- Only the cluster barrier's own lines count its rounds. -/
theorem step_clu {i : Instr Nat} (h : Took e s i r s') (hi : isClu i = false) (hw : wrOk i = true) : s'.clu = s.clu := by
  obtain ⟨told, pick, h⟩ := h
  cases i with
  | cluArrive | cluWait => cases hi
  | trap => cases h
  | exit | fence | groupCommit | launchDependents | asyncWait | bra => cases h; rfl
  | barWarp => exact meet_clu (barWarp_step h) (fun u hu => by cases hu; rfl)
  | tcWait => exact meet_clu h (fun u hu => by cases hu; rfl)
  | bar b n f =>
    cases f with
    | arrive | red => cases hw
    | sync =>
      simp only [Instr.step] at h
      iterate 4 (replace h := bind_iff.1 h; obtain ⟨_, _, h⟩ := h)
      rename_i x hx
      cases hx
      exact meet_clu h (fun u hu => by cases hu; rfl)
  | shfl =>
    simp only [Instr.step] at h
    iterate 3 (replace h := bind_iff.1 h; obtain ⟨_, -, h⟩ := h)
    exact meet_clu h (fun u hu => by obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hu; rfl)
  | vote | redux =>
    simp only [Instr.step] at h
    replace h := bind_iff.1 h; obtain ⟨_, -, h⟩ := h
    exact meet_clu h (fun u hu => by cases hu; rfl)
  | elect =>
    simp only [Instr.step] at h
    iterate 2 (replace h := bind_iff.1 h; obtain ⟨_, -, h⟩ := h)
    exact meet_clu h (fun u hu => by cases hu; rfl)
  | setmaxnreg =>
    simp only [Instr.step] at h
    replace h := bind_iff.1 h; obtain ⟨_, -, h⟩ := h
    exact meet_clu h (fun u hu => by cases hu; rfl)
  | alloc a n =>
    simp only [Instr.step] at h
    iterate 6 (replace h := bind_iff.1 h; obtain ⟨_, -, h⟩ := h)
    obtain ⟨rs, -, h⟩ := tcStep_iff h
    exact meet_clu h (fun u hu => by cases hu; rfl)
  | dealloc a n =>
    simp only [Instr.step] at h
    iterate 4 (replace h := bind_iff.1 h; obtain ⟨_, -, h⟩ := h)
    obtain ⟨rs, -, h⟩ := tcStep_iff h
    exact meet_clu h (fun u hu => by cases hu; rfl)
  | ld sem sp n ds a =>
    simp only [Instr.step, loadStep] at h
    iterate 2 (replace h := bind_iff.1 h; obtain ⟨_, -, h⟩ := h)
    rw [← (Prod.mk.inj (Option.some.inj h)).2]
    change (List.foldl _ s _).clu = s.clu
    refine foldl_clu _ ?_ _ s
    exact fun _ _ => rfl
  | unpack w ds a =>
    simp only [Instr.step] at h
    replace h := bind_iff.1 h; obtain ⟨_, -, h⟩ := h
    rw [← (Prod.mk.inj (Option.some.inj h)).2]
    change (List.foldl _ s _).clu = s.clu
    refine foldl_clu _ ?_ _ s
    exact fun _ _ => rfl
  | tcLd sh pk ds a o hh =>
    simp only [Instr.step] at h
    iterate 2 (replace h := bind_iff.1 h; obtain ⟨_, -, h⟩ := h)
    unfold tcIssue at h
    replace h := bind_iff.1 h
    obtain ⟨⟨r1, z⟩, h1, h⟩ := h
    obtain ⟨-, h2⟩ := Prod.mk.inj (Option.some.inj h)
    rw [← h2]
    exact meet_clu h1 (fun u hu => by
      cases hu
      refine foldl_clu _ ?_ _ s
      exact fun _ _ => rfl)
  | stmatrix n tr a xs =>
    simp only [Instr.step] at h
    iterate 2 (replace h := bind_iff.1 h; obtain ⟨_, -, h⟩ := h)
    split at h
    · replace h := bind_iff.1 h; obtain ⟨_, -, h⟩ := h
      exact meet_clu h (fun u hu => by cases hu; rfl)
    · replace h := bind_iff.1 h; obtain ⟨_, -, h⟩ := h
      exact meet_clu h (fun u hu => by cases hu)
  | waitLoop o sc d a ph q body p pos hint =>
    simp only [Instr.step] at h
    iterate 3 (replace h := bind_iff.1 h; obtain ⟨_, -, h⟩ := h)
    replace h := bind_iff.1 h; obtain ⟨s1, h1, h⟩ := h
    iterate 2 (replace h := bind_iff.1 h; obtain ⟨_, -, h⟩ := h)
    rw [← (Prod.mk.inj (Option.some.inj h)).2]
    change s1.clu = s.clu
    have h9 := body_clu (show runBody (TState.val e) (s.set d 1) body = some s1 from h1)
    exact h9
  | spin sem sp k d a body p pos =>
    simp only [Instr.step] at h
    iterate 4 (replace h := bind_iff.1 h; obtain ⟨_, -, h⟩ := h)
    rw [← (Prod.mk.inj (Option.some.inj h)).2]
    exact iter_clu
  | cpBulk dw sw dst src sz mb cm g =>
    simp only [Instr.step] at h
    iterate 9 (replace h := bind_iff.1 h; obtain ⟨_, -, h⟩ := h)
    exact (congrArg TState.clu (Prod.mk.inj (Option.some.inj h)).2).symm
  | mma kd a o a1 aT b i ms sc en =>
    simp only [Instr.step] at h
    iterate 5 (replace h := bind_iff.1 h; obtain ⟨_, -, h⟩ := h)
    exact (congrArg TState.clu (Prod.mk.inj (Option.some.inj h)).2).symm
  | tcCp sh a o q =>
    simp only [Instr.step] at h
    iterate 6 (replace h := bind_iff.1 h; obtain ⟨_, -, h⟩ := h)
    exact (congrArg TState.clu (Prod.mk.inj (Option.some.inj h)).2).symm
  | commit a m =>
    simp only [Instr.step] at h
    iterate 4 (replace h := bind_iff.1 h; obtain ⟨_, -, h⟩ := h)
    exact (congrArg TState.clu (Prod.mk.inj (Option.some.inj h)).2).symm
  | st | alu | approx | policy | atom | red | stAsync | mbInit | arrive | mapa | prefetchMap =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    casesm* _ ∧ _, ∃ _, _
    subst_vars; rfl
  | _ => cases hw

theorem meet_leaves {i : Instr Nat} {x : Nat} {ord : Bool} {told : Told} {pick : Pick} {rest : List (List (Ev Loc))} {so : Option State} {ok : Bool} (h : meetStep e s i x ord told pick rest so ok = some (r, s')) (hf : r.fails = false) : ∃ u, so = some u ∧ s'.clu = u.clu := by
  obtain ⟨_, -, h1, h2⟩ := meet_any h
  split at h1
  · rename_i hc
    rw [ite_eq_left hc] at h2
    cases so with
    | none => exfalso; simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h1; rw [← h1] at hf; simp [StepOut.fail, StepOut.fails] at hf
    | some u => exact ⟨u, rfl, by rw [← h2]; rfl⟩
  · exfalso
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h1
    rw [← h1] at hf; simp [StepOut.fail, StepOut.fails] at hf

/-- The cluster barrier's lines. -/
def clus : List (Nat × Int) := [(118, 1), (119, 1), (240, 1), (241, 1)]
theorem clu_lines : ((List.range len).all fun p => decide (wt clus p = if isClu (line p).2 then 1 else 0) && (!isClu (line p).2 || (line p).1.isNone)) = true := by decide +kernel
theorem clu_pot : ∀ q < len, potOk (tab [(0, 119, 0), (119, 120, 1), (120, 241, 2), (241, 242, 3)]) clus q = true := tab_ok (by decide +kernel)

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

/-- **The lane that the launch elects in a thread's warp**, each time the warp elects one. -/
def led (k : KLaunch) (d : KDecoded) (t : Thread k) : Nat := (((env k d t).elected full).map Fin.val).getD 0

namespace World

/-- A thread's rounds of the cluster barrier are its visits to the barrier's lines. -/
theorem clu_at {t : Thread k} : ∀ {i}, i ≤ (W.runs t).length → W.Clean t i → ((W.st t i).clu : Int) = weigh (W.st t) clus i := by
  have T := W.way t
  intro i
  induction i with
  | zero => intro _ _; rw [T.start.1]; rfl
  | succ i ih =>
    intro hi hc
    have N := T.nx (i := i) (by omega)
    have h1 := List.all_eq_true.1 clu_lines _ (List.mem_range.2 N.lt)
    rw [Bool.and_eq_true, decide_eq_true_eq] at h1
    rw [weigh_succ, ← ih (by omega) fun h => hc (by omega), h1.1]
    have hw := List.all_eq_true.1 wr_forms _ (List.mem_range.2 N.lt)
    have hgd := List.all_eq_true.1 guarded _ (List.mem_range.2 N.lt)
    generalize hl : line (W.st t i).pc = l at h1 hw hgd ⊢; obtain ⟨g, i0⟩ := l
    cases hk : isClu i0 with
    | false =>
      have : (W.st t (i + 1)).clu = (W.st t i).clu := by
        rcases N.next with hv | hf
        · cases g with
          | none => exact step_clu (N.step_of hl hv) hk hw
          | some g =>
            unfold Valid at hv
            rw [N.fetch, hl] at hv
            obtain ⟨told, pick, hv⟩ := hv
            simp only [step] at hv
            replace hv := bind_iff.1 hv
            obtain ⟨gb, -, hv⟩ := hv
            cases gb with
            | false => exact (congrArg TState.clu (Prod.mk.inj (Option.some.inj hv)).2).symm
            | true => exact step_clu ⟨told, pick, hv⟩ hk hw
        · rw [(N.fails hl hf).2.1]
      simp [this]
    | true =>
      have hg : g = none := by have := h1.2; rw [hk] at this; simpa using this
      subst hg
      have hf : ((W.runs t)[i]).fails = false := hc (Nat.lt_succ_self i) (List.getElem?_eq_getElem (by omega)) (by rw [show line (W.pc t i) = _ from hl]; cases i0 <;> first | rfl | cases hk)
      obtain ⟨told, pick, h⟩ := N.took hl hf
      have : (W.st t (i + 1)).clu = (W.st t i).clu + 1 := by
        cases i0 <;> first | cases hk | skip
        all_goals
          simp only [Instr.step] at h
          replace h := bind_iff.1 h; obtain ⟨_, -, h⟩ := h
          obtain ⟨u, h2, h3⟩ := meet_leaves h hf
          cases h2; exact h3
      rw [this]; simp

theorem led_at (W : World k d C) (t : Thread k) : ∃ l : Fin 32, (env k d t).elected full = some l ∧ l.val = led k d t := by
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 (elects (W.set.lanes t))
  exact ⟨l, hl, by unfold led; rw [hl]; rfl⟩
theorem led_lt (W : World k d C) (t : Thread k) : led k d t < 32 := by obtain ⟨l, -, h⟩ := W.led_at t; rw [← h]; exact l.isLt
theorem led_mate (W : World k d C) {t u : Thread k} (h : Mate t u) : led k d t = led k d u := by unfold led; rw [(W.mates h).led]
end World
end Lachesis.MegaMoe
