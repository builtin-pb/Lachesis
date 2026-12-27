import Kernels.SparseAttention.BankMode

/-! # Correspondence between instruction seats and Ring2 seats -/

namespace Lachesis.SparseAttention.Bank
open Front Exec.Ring2

variable {o n s u v p q : Nat} {f : Nat → Bool}

theorem ordered (f : Nat → Bool) (o : Nat) :
    (credits f o).Pairwise (fun a b => a.1 < b.1) := by
  unfold credits
  split
  · refine List.pairwise_flatMap.mpr ⟨?_,?_⟩
    · intro i _
      apply List.pairwise_map.mpr
      rw [List.pairwise_iff_getElem]
      intro i j hi hj lt
      simpa using lt
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj lt a ha b hb
      simp only [List.getElem_range] at ha hb
      have := (strip_pos ha).2.1
      have := (strip_pos hb).1
      omega
  · apply List.pairwise_map.mpr
    rw [List.pairwise_iff_getElem]
    intro i j hi hj lt
    simpa using lt

def Index (f : Nat → Bool) (o s p : Nat) : Prop :=
  (s < count o ∧ p = s) ∨ ∃ i b, (credits f o)[i]? = some (s,b) ∧ p = count o + i

theorem Index.bound (h : Index f o s p) : p < (mode f o).slots := by
  simp only [mode,Mode.slots,List.length_replicate,List.length_map]
  rcases h with ⟨_,rfl⟩|⟨i,b,hi,rfl⟩
  · omega
  · have := (List.getElem?_eq_some_iff.mp hi).1
    omega

theorem Index.raw (h : Index f o s p) (h' : Index f o u p) : s = u := by
  rcases h with ⟨_,rfl⟩|⟨i,b,hi,rfl⟩ <;> rcases h' with ⟨_,e⟩|⟨j,c,hj,e⟩
  · exact e
  · omega
  · omega
  · obtain rfl := Nat.add_left_cancel e
    exact congrArg Prod.fst (Option.some.inj (hi.symm.trans hj))

theorem Index.unique (h : Index f o s p) (h' : Index f o s q) : p = q := by
  rcases h with ⟨_,rfl⟩|⟨i,b,hi,rfl⟩ <;> rcases h' with ⟨_,rfl⟩|⟨j,c,hj,rfl⟩
  · rfl
  · have := (credit_pos (List.mem_of_getElem? hj)).1
    simp only at this
    omega
  · have := (credit_pos (List.mem_of_getElem? hi)).1
    simp only at this
    omega
  · obtain ⟨li,ei⟩ := List.getElem?_eq_some_iff.mp hi
    obtain ⟨lj,ej⟩ := List.getElem?_eq_some_iff.mp hj
    have lt := List.pairwise_iff_getElem.mp (ordered f o)
    rcases lt_trichotomy i j with h|rfl|h
    · have := lt i j li lj h
      simp [ei,ej] at this
    · rfl
    · have := lt j i lj li h
      simp [ei,ej] at this

theorem Index.announced (h : Index f o s p) (hs : s < count o) :
    (mode f o).upd p = .mb 1 (pledge o) := by
  have e := h.unique (q := s) (.inl ⟨hs,rfl⟩)
  subst p
  simp [mode,Mode.upd,hs,List.getD,List.getElem?_replicate]

def amount (f : Nat → Bool) (o s : Nat) :=
  if gather o ∧ f ((s-1)/16) then 8192 else payment o

theorem credit_value (h : (s,v) ∈ credits f o) : v = amount f o s := by
  unfold credits at h
  unfold amount
  split at h
  · rename_i hg
    obtain ⟨u,_,hu⟩ := List.mem_flatMap.mp h
    obtain ⟨j,hj,eq⟩ := List.mem_map.mp hu
    have := List.mem_range.mp hj
    have hj' : j < 16 := by split at this <;> omega
    cases eq
    rw [show (1+16*u+j-1)/16 = u by omega]
    simp [hg,payment,show o ≠ 229400 by unfold gather at hg;omega,
      show o ≠ 229408 by unfold gather at hg;omega]
  · rename_i hg
    obtain ⟨j,_,eq⟩ := List.mem_map.mp h
    cases eq
    simp [hg]

theorem Index.paid (h : Index f o s p) (hs : count o ≤ s) :
    (mode f o).upd p = .mb 0 (-((amount f o s : Nat) : Int)) := by
  rcases h with ⟨_,rfl⟩|⟨i,b,hi,rfl⟩
  · omega
  · have eq := credit_value (List.mem_of_getElem? hi)
    simp [mode,Mode.upd,List.getD,List.getElem?_map,hi,eq]

end Lachesis.SparseAttention.Bank
