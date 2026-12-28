import Kernels.FA4SplitContext.CorrProductInputs
import Kernels.FA4SplitContext.CorrProductPlan

/-! # The actual accumulator chain used in the partial output
Index O by the key tiles in processing order. It is the lane's word
in the fourth product of that tile, before any later rescaling. -/
namespace Lachesis.FA4SplitContext.Corr.Fix
open Front Flow Prepare Partial Tile Matrix
open FA4Causal.V (halfOf)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a}

set_option maxHeartbeats 1000000 in
theorem Certified.values (C : Certified H) (F : Frame H)
    (D : W15.Domains H) (G : W15.Setup H)
    (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t) (U : H.Units)
    (K : Soft.Certified H) (L : Matrix.Tensor.Lifetime H)
    (exits : ∀ t : S.Thread, t.1.val=1 → ∃ q k e, H.X.ev e = .own t q k .exit)
    (B : Block c) (s t : S.Thread) (i e : Nat) (ht : t.1.val=1)
    (owner : t.2.1.val=c.owner B.b (256*B.m) B.h B.s)
    (thread : t.2.2.val=logThread i) (he : e<128)
    (g : Groups H) (record : Recorded H B t.2.1.val (i/128%2) g)
    (sources : Sources H B t.2.1.val (i/128%2) g) (dots : Block.DotsAt H B s i e g) :
    let u := i/128%2
    let Z := Soft.actual H s B
    let V := fun j m => Partial.column c f.ℓ B.b B.h e (Partial.start (high c B.b B.s) j + m)
    ∃ O : Nat → Nat, Products 4 (halfOf (Z.cell 0)) (V 0) 0 (O 0) ∧
      (∀ j, j+1 < Soft.size B →
        let Y := Block.factors H B t (turns c B.b B.s-(j+1)) u
        (Y.mask u ≠ 0 → Y.previous (e/16) (e%16) = O j) ∧
        Products 4 (halfOf (Z.cell (j+1))) (V (j+1))
          (Block.adjusted H B t j u e (O j)) (O (j+1))) ∧
      (Block.finals H B t u).accum (e/8) (e%8) = O (Soft.size B-1) := by
  have warp : t.2.2.val/128=2 := by rw [thread,logThread];omega
  have row : t.2.2.val%128=i%128 := by rw [thread,logThread];omega
  obtain ⟨lane⟩ := Block.completed C U ht warp owner.symm (exits t ht)
  have hu : i/128%2<2 := by omega
  have A : Block.Chain lane (i/128%2) g :=
    ⟨hu,record,sources,L,C,fun hd T => T.bracket F D G R C K record hu hd⟩
  have later := fun j (hj : j<Soft.size B) => A.later F he hj
  rw [row] at later
  refine ⟨fun j => bits (g.pv j 3).packed (32*(128*(i%128)+e)) 32,?_,?_,?_⟩
  · have pos := (Soft.extent B H.contract).1
    exact dots.product pos ⟨0,by simp,by simp [bits]⟩ (later 0 pos)
  · intro j hj
    have h := A.advance F he hj
    dsimp only at h
    rw [row] at h
    obtain ⟨prev,m,val,word⟩ := h
    exact ⟨prev,dots.product hj ⟨m,by rw [if_neg (by omega)];exact val,word⟩
      (later (j+1) hj)⟩
  have final := A.finish he
  rw [row] at final
  exact final

end Lachesis.FA4SplitContext.Corr.Fix
#print axioms Lachesis.FA4SplitContext.Corr.Fix.Certified.values
