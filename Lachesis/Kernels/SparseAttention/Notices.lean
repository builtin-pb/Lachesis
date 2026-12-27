import Kernels.SparseAttention.Quiet

/-! # The prologue writes in program order

Keep the records concerning the barrier bank and CTA barrier zero.
Before the body they can only be the lane's own initializations, in
order, and then its arrival and wait on the common barrier. -/

namespace Lachesis.SparseAttention.History
open Front Warp

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {H : History k d}
    {i j n m p pc arg : Nat} {r : Rec} {u : Told} {ord ok present : Bool}

def bank (t : Thread k) : List (Nat × MbCount) :=
  if elected t then
    if wp t = 0 then controlWords else if wp t = 1 then pipelineWords else []
  else []

def fresh (c : Nat) (w : Nat × MbCount) : Rec :=
  ⟨[[.acc ⟨mb c w.1, .fresh w.2⟩]],[]⟩

open Classical in
noncomputable def notices (H : History k d) (t : Thread k) (n : Nat) : List Rec :=
  ((H.runs t).take n).filter (fun r => decide (¬Quiet r))

theorem notices_zero (H : History k d) (t : Thread k) : H.notices t 0 = [] := by
  simp [notices]

theorem notices_step (hr : (H.runs t)[i]? = some r) :
    H.notices t (i+1) = H.notices t i ++ (by classical exact if Quiet r then [] else [r]) := by
  classical
  obtain ⟨lt,e⟩ := List.getElem?_eq_some_iff.mp hr
  rw [notices,notices,List.take_succ_eq_append_getElem lt,e,List.filter_append]
  by_cases h : Quiet r <;> simp [h]

theorem notices_same (hr : (H.runs t)[i]? = some r) (hq : Quiet r) :
    H.notices t (i+1) = H.notices t i := by
  rw [notices_step hr,ite_eq_left hq,List.append_nil]

theorem notices_skip (le : i ≤ j)
    (silent : ∀ n, i ≤ n → n < j → (H.runs t)[n]? = some ⟨[],[]⟩) :
    H.notices t j = H.notices t i := by
  induction j,le using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    rw [notices_same (silent j hj (by omega)) Quiet.empty]
    exact ih (fun _ a b => silent _ a (by omega))

theorem notices_before (hr : (H.runs t)[i]? = some r) (hq : ¬Quiet r)
    (lt : i < j) : (H.notices t i).length < (H.notices t j).length := by
  have h : H.notices t (i+1) <+: H.notices t j := by
    unfold notices
    have sub := List.take_prefix (i+1) ((H.runs t).take j)
    rw [List.take_take,min_eq_left lt] at sub
    exact sub.filter _
  have len := h.length_le
  rw [notices_step hr,ite_eq_right hq,List.length_append,List.length_singleton] at len
  exact len

def InPlace (H : History k d) (t : Thread k) (n : Nat) (r : Rec) : Prop :=
  Quiet r ∨
  (∃ a w b, bank t = a ++ w::b ∧ H.notices t n = a.map (fresh t.1) ∧ r = fresh t.1 w) ∨
  (∃ m u, 2 ≤ m ∧ H.notices t n = (bank t).map (fresh t.1) ∧ r = barrier t m u)

theorem range_bank (t : Thread k) {w} (h : w ∈ bank t) : 229400 ≤ w.1 ∧ w.1 < 229640 := by
  unfold bank at h
  split_ifs at h <;> first
    | exact of_decide_eq_true ((List.all_eq_true.mp
        (show controlWords.all (fun w => decide (229400 ≤ w.1 ∧ w.1 < 229640)) = true by decide +kernel)) _ h)
    | exact of_decide_eq_true ((List.all_eq_true.mp
        (show pipelineWords.all (fun w => decide (229400 ≤ w.1 ∧ w.1 < 229640)) = true by decide +kernel)) _ h)
    | cases h

theorem fresh_visible {w} (h : w ∈ bank t) : ¬Quiet (fresh t.1 w) := by
  intro q
  have v : ∀ l ∈ mb t.1 w.1, Away l := (q.2 _ (List.mem_singleton_self _) (.acc _) (List.mem_singleton_self _)).1
  have hm : sm t.1 w.1 ∈ mb t.1 w.1 :=
    List.mem_map.mpr ⟨0, List.mem_range.mpr (by decide), rfl⟩
  exact (v _ hm).2.1 _ _ rfl (.inl (range_bank t h))

end Lachesis.SparseAttention.History
