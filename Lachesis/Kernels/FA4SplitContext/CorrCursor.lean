import Kernels.FA4SplitContext.CorrTape

/-! # Recovering the location of a data-dependent loop iteration -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Block
open Front Flow Prepare Tile
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {t u : S.Thread} {B : Block c} {H : History c S p f a}
  {j r d : Nat}

theorem advance (H : History c S p f a) (B : Block c) (t : S.Thread) (r : Nat) (hd : d<2) :
    cursor H B (B.roundIndex r d+1) t =
      cursor H B (B.roundIndex r d) t + (one t (factors H B t r) d).length := by
  have rem : B.roundIndex r d % 2 = d := by unfold roundIndex; omega
  rw [cursor]
  simp only [rem]
  rfl

theorem rewind (H : History c S p f a) (B : Block c) (t : S.Thread)
    (hr : r < turns c B.b B.s) :
    cursor H B (2*(turns c B.b B.s-r)) t =
      cursor H B (2*(turns c B.b B.s-(r+1))) t +
      (one t (factors H B t r) 0).length + (one t (factors H B t r) 1).length := by
  have at0 : B.roundIndex r 0 = 2*(turns c B.b B.s-(r+1)) := by unfold roundIndex; omega
  have at1 : B.roundIndex r 1 = B.roundIndex r 0+1 := rfl
  have at2 : 2*(turns c B.b B.s-r) = B.roundIndex r 1+1 := by unfold roundIndex; omega
  rw [at2,advance H B t _ (by decide),at1,advance H B t _ (by decide),at0]

theorem finish (H : History c S p f a) (B : Block c) (t : S.Thread)
    (le : r ≤ turns c B.b B.s) :
    (B.earlyActions p f t (factors H B t)).length =
      cursor H B (2*(turns c B.b B.s-r)) t + (series t (factors H B t) r).length := by
  have eq : ∀ i ≤ turns c B.b B.s,
      cursor H B (2*(turns c B.b B.s-i)) t + (series t (factors H B t) i).length =
        cursor H B (2*turns c B.b B.s) t := by
    intro i hi
    induction i with
    | zero => simp [series]
    | succ i ih =>
      have prev := ih (by omega)
      rw [rewind H B t (by omega)] at prev
      rw [series,List.length_append,List.length_append]
      omega
  rw [eq r le,← eq _ (le_refl _),Nat.sub_self,Nat.mul_zero,cursor]
  simp only [earlyActions,List.length_append,Nat.add_assoc]

theorem factors_common (H : History c S p f a) (B : Block c) (r d : Nat)
    (hk : t.1.val=u.1.val) (hx : t.2.1.val=u.2.1.val)
    (hw : t.2.2.val/32=u.2.2.val/32) :
    (factors H B t r d).factor = (factors H B u r d).factor :=
  readFactors_common H hk hx hw

end Lachesis.FA4SplitContext.Corr.Fix.Block

#print axioms Lachesis.FA4SplitContext.Corr.Fix.Block.finish
