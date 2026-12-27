import Kernels.SparseAttention.CancelStart

/-! # Numbering the scheduler actions on all executed prefixes

Read the letters of the longest available prefix of each thread. Its
last record may have just one event in the execution. Between two steps
the clock either stays put or advances over a single scheduler action.
Readers other than thread 296 skip the first four actions. -/

namespace Lachesis.SparseAttention.CLC
open Front Shield

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {H : History k d}
    {start : Thread k → Nat} {i j n p : Nat} {rs : List Rec} {r : Rec}

private theorem labels (hl : Letters t n p rs) :
    ∃ F : Nat → Nat × Nat, F 0 = (n,p) ∧
      ∀ {i r}, rs[i]? = some r →
        Letter t (F i).1 (F i).2 r (F (i+1)).1 (F (i+1)).2 := by
  induction hl with
  | @nil n p => exact ⟨fun _ => (n,p),rfl,by simp⟩
  | @cons n p r n' p' rs h _ ih =>
    obtain ⟨f,h0,hf⟩ := ih
    refine ⟨fun i => Nat.casesOn i (n,p) f,rfl,?_⟩
    intro i r' hr
    cases i with
    | zero =>
      cases hr
      change Letter t n p r (f 0).1 (f 0).2
      rw [h0]
      exact h
    | succ i => exact hf (i := i) hr

private theorem number (A : Started H start) (t : Thread k) :
    ∃ F : Nat → Nat × Nat, F (start t) = (0,0) ∧
      ∀ {i r}, H.Past t i → start t ≤ i → (H.runs t)[i]? = some r →
        Letter t (F i).1 (F i).2 r (F (i+1)).1 (F (i+1)).2 := by
  classical
  let eligible := fun i => H.Past t i ∧ start t ≤ i ∧ i < (H.runs t).length
  by_cases hex : ∃ i, eligible i
  swap
  · refine ⟨fun _ => (0,0),rfl,fun {i r} hi le hr => ?_⟩
    exact (hex ⟨i,hi,le,(List.getElem?_eq_some_iff.mp hr).1⟩).elim
  obtain ⟨x,hx⟩ := hex
  let m := Nat.findGreatest eligible (H.runs t).length
  have hm : eligible m := Nat.findGreatest_spec hx.2.2.le hx
  obtain ⟨f,h0,hf⟩ := labels (A.post hm.1 hm.2.1 (List.getElem?_eq_getElem hm.2.2))
  refine ⟨fun i => f (i - start t),by simp only [Nat.sub_self,h0],fun {i r} hi le hr => ?_⟩
  have bound := (List.getElem?_eq_some_iff.mp hr).1
  have im : i ≤ m := Nat.le_findGreatest bound.le (show eligible i from ⟨hi,le,bound⟩)
  dsimp only
  rw [show i + 1 - start t = i - start t + 1 by omega]
  apply hf
  rw [List.getElem?_drop, Nat.add_sub_of_le le, List.getElem?_take_of_lt (by omega)]
  exact hr

structure Clock (H : History k d) (start : Thread k → Nat) extends Started H start where
  F : Thread k → Nat → Nat × Nat
  zero : ∀ t, F t (start t) = (0,0)
  step : ∀ {t i r}, H.Past t i → start t ≤ i → (H.runs t)[i]? = some r →
    Letter t (F t i).1 (F t i).2 r (F t (i+1)).1 (F t (i+1)).2

noncomputable def Started.clock (A : Started H start) : Clock H start :=
  ⟨A,fun t => (number A t).choose,fun t => (number A t).choose_spec.1,
    fun {t} => (number A t).choose_spec.2⟩

namespace Clock
variable {C : Clock H start}

def now (C : Clock H start) (t : Thread k) (i : Nat) : Nat :=
  7 * (C.F t i).1 + (C.F t i).2

structure Site (C : Clock H start) (t : Thread k) (i : Nat) : Prop where
  past : H.Past t i
  le : start t ≤ i
  lt : i < (H.runs t).length

theorem Site.rec_ (h : C.Site t i) : ∃ r, (H.runs t)[i]? = some r :=
  ⟨_,List.getElem?_eq_getElem h.lt⟩

theorem Site.prev (h : C.Site t i) (hl : start t ≤ j) (hu : j ≤ i) : C.Site t j :=
  ⟨h.past.mono hu,hl,hu.trans_lt h.lt⟩

theorem Site.step (h : C.Site t i) (hr : (H.runs t)[i]? = some r) :
    Letter t (C.F t i).1 (C.F t i).2 r (C.F t (i+1)).1 (C.F t (i+1)).2 :=
  C.step h.past h.le hr

private theorem advance {n p m q : Nat} (h : Letter t n p r m q) :
    7*n+p ≤ 7*m+q := by
  cases h <;> first | omega | (split_ifs at * <;> omega)

theorem Site.mono (h : C.Site t i) (hl : start t ≤ j) (hu : j ≤ i) : C.now t j ≤ C.now t i := by
  induction i,hu using Nat.le_induction with
  | base => exact le_rfl
  | succ i hi ih =>
    have prev := h.prev (hl.trans hi) (Nat.le_succ i)
    obtain ⟨r,hr⟩ := prev.rec_
    exact (ih prev).trans (advance (prev.step hr))

theorem Site.cross (h : C.Site t i) (x : Nat) (hx : x < C.now t i) :
    ∃ j, j < i ∧ C.Site t j ∧ C.now t j ≤ x ∧ x < C.now t (j+1) := by
  induction i with
  | zero => have := h.le; unfold now at hx; rw [show 0 = start t by omega, C.zero] at hx; omega
  | succ i ih =>
    have := h.le
    by_cases eq : i+1 = start t
    · unfold now at hx; rw [eq, C.zero] at hx; omega
    have prev := h.prev (j := i) (by omega) (by omega)
    by_cases lt : x < C.now t i
    · obtain ⟨j, hj, he⟩ := ih prev lt
      exact ⟨j,by omega,he⟩
    · exact ⟨i, by omega, prev, by omega, hx⟩

end Clock
end Lachesis.SparseAttention.CLC
