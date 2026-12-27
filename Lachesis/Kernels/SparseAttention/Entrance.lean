import Kernels.SparseAttention.Body

/-! # The record which starts the body of the CTA -/

namespace Lachesis.SparseAttention.History
open Front Warp

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {H : History k d}
  {i j m : Nat} {r : Rec} {u : Told}

def barrier (t : Thread k) (m : Nat) (u : Told) : Rec :=
  ⟨Tree.met t m 125 0 false u ++ launchTail t u,[]⟩

def Entered (H : History k d) (t : Thread k) (j : Nat) : Prop :=
  ∃ m u, 2 ≤ m ∧ (H.runs t)[j]? = some (barrier t m u)

open Classical in
noncomputable def start (H : History k d) (t : Thread k) : Nat :=
  if h : ∃ j, H.Entered t j then Nat.find h + 1 else (H.runs t).length + 1

theorem Entered.start_le (h : H.Entered t j) : H.start t ≤ j + 1 := by
  classical
  have ex : ∃ i, H.Entered t i := ⟨j,h⟩
  rw [start,dite_eq_left ex]
  exact Nat.succ_le_succ (Nat.find_min' ex h)

theorem first_bar (le : H.start t ≤ i) (hi : i ≤ (H.runs t).length) :
    ∃ j, H.start t = j+1 ∧ H.Entered t j := by
  classical
  unfold start at *
  split at le
  · rename_i ex
    rw [dite_eq_left ex]
    exact ⟨_,rfl,Nat.find_spec ex⟩
  · omega

theorem bar_meet (t : Thread k) (m : Nat) (u : Told) :
    MeetR (barrier t m u) (.meet t.1 (wp t) full m) ⟨125,0⟩ u.ins := ⟨0,0,rfl⟩

theorem Entered.body (h : H.Entered t j) (past : H.Past t j) :
    ∃ m, Flow.At (fun _ => True) (H.st t (j+1)) 126 m (common t) ∧ (3 ≤ wp t → m = 3) := by
  obtain ⟨m,u,hm,hr⟩ := h
  exact ⟨m+1,handoff hr (bar_meet t m u) hm past rfl⟩

theorem Entered.eq (h : H.Entered t j) (past : H.Past t j) : H.start t = j+1 := by
  have le := h.start_le
  obtain ⟨m,u,_,hr⟩ := h
  have len := (List.getElem?_eq_some_iff.mp hr).1
  obtain ⟨i,hi,hb⟩ := first_bar le len
  by_contra ne
  obtain ⟨_,hs,-⟩ := hb.body (past.mono (by omega))
  have lo := later hs.pc.ge (show i+1 ≤ j by omega) len.le
  have : 125 = (H.st t j).pc := offer_site hr (bar_meet t m u)
  omega

theorem since_bar (le : H.start t ≤ i) (past : H.Past t i) (hi : i ≤ (H.runs t).length) :
    ∃ m, Flow.At (fun _ => True) (H.st t (H.start t)) 126 m (common t) ∧ (3 ≤ wp t → m = 3) := by
  obtain ⟨j,e,h⟩ := first_bar le hi
  rw [e]
  exact h.body (past.mono (by omega))

end Lachesis.SparseAttention.History
