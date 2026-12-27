import Kernels.SparseAttention.MmaProfileLine

/-! # Positions of the interleaved QK and PV issues

The first score step waits once for the main query copy. It has no
preceding value step. Every later score is followed by the preceding
value, and the last value alone drains the pipeline. -/

namespace Lachesis.SparseAttention.Mma
open Front Lachesis.SparseAttention.Tree

def scoreAt (j : Nat) := if j = 0 then 39 else 28+44*j
def valueAt (N j : Nat) := scoreAt (j+1) + if j+1 < N then 32 else 0
def size (N : Nat) := 40+44*N

variable {k : KLaunch} {q : Tree} {c r p I i j N s : Nat} {a : Bool}

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option pp.maxSteps 160

theorem queryFlat : Flat (queryStage k c r s p q) q 38 := by
  iterate 38 refine .step rfl ?_
  exact .nil

theorem scoreFlat : Flat (scores c p i j q) q (if j = 0 then 33 else 32) := by
  unfold scores
  split
  · iterate 33 refine .step rfl ?_
    exact .nil
  · iterate 32 refine .step rfl ?_
    exact .nil

theorem valueFlat : Flat (valuesTile c s i a q) q 12 := by
  iterate 12 refine .step rfl ?_
  exact .nil

theorem productsFlat : Flat (products c i j q) q (if j = 0 then 0 else 12) := by
  unfold products
  split
  · exact .nil
  · exact valueFlat

theorem queryToTurn (hj : j ≤ tiles k r) :
    Flat (issueRow k c r p I q) (turns c p q (I+j) j (tiles k r-j)) (scoreAt j) := by
  induction j with
  | zero =>
    unfold issueRow
    exact .step rfl queryFlat
  | succ j ih =>
    have prior := ih (by omega)
    rw [show tiles k r-j = tiles k r-(j+1)+1 by omega,turns] at prior
    rw [show scoreAt (j+1) = scoreAt j+(if j=0 then 33 else 32)+(if j=0 then 0 else 12)
      by cases j with
        | zero => rfl
        | succ j => simp only [scoreAt,Nat.succ_ne_zero,↓reduceIte]; omega]
    exact (prior.join scoreFlat).join productsFlat

theorem drained (hN : 0 < tiles k r) : Flat (issueRow k c r p I q) q (size (tiles k r)) := by
  have h := queryToTurn (k := k) (c := c) (p := p) (I := I) (q := q) (r := r) le_rfl
  rw [Nat.sub_self,turns] at h
  have t := h.join productsFlat
  rw [scoreAt,ite_eq_right (by omega : tiles k r ≠ 0),ite_eq_right (by omega : tiles k r ≠ 0)] at t
  exact (show 28+44*tiles k r+12 = size (tiles k r) by unfold size; omega) ▸ t

theorem scoreNode (hj : j < tiles k r) (z : Nat) :
    ∃ tail, node (issueRow k c r p I q) (scoreAt j+z) = node (scores c p (I+j) j tail) z := by
  rw [(queryToTurn hj.le).at_end,show tiles k r-j = tiles k r-(j+1)+1 by omega,turns]
  exact ⟨_,rfl⟩

theorem valueNode (hj : j < tiles k r) (z : Nat) :
    ∃ tail, node (issueRow k c r p I q) (valueAt (tiles k r) j+z) =
      node (valuesTile c ((I+j)%3) (I+j) (j != 0) tail) z := by
  have h := queryToTurn (k := k) (c := c) (p := p) (I := I) (q := q) (r := r) (j := j+1) hj
  have acc : (j+1 != 1) = (j != 0) := by simp
  unfold valueAt
  split
  · rename_i lt
    rw [show tiles k r-(j+1) = tiles k r-(j+2)+1 by omega,turns] at h
    have h' := h.join scoreFlat
    rw [ite_eq_right (by omega : j+1 ≠ 0)] at h'
    rw [h'.at_end,products,ite_eq_right (by omega : j+1 ≠ 0),acc,
      show I+(j+1)-1 = I+j by omega]
    exact ⟨_,rfl⟩
  · rename_i ge
    rw [show tiles k r-(j+1) = 0 by omega,turns] at h
    rw [Nat.add_zero,h.at_end,products,ite_eq_right (by omega : j+1 ≠ 0),acc,
      show I+(j+1)-1 = I+j by omega]
    exact ⟨_,rfl⟩

end Lachesis.SparseAttention.Mma
