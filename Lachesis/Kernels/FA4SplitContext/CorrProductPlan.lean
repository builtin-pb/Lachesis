import Kernels.FA4SplitContext.MatrixGroups
import Kernels.FA4SplitContext.CorrObserved

/-! # The four multiply-accumulates for one output component
An instruction's arithmetic uses its actual accumulator input. The first
instruction of the first tile has no such read. The other three inputs
come from the preceding instruction's packed output. -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Block
open Front Flow Prepare Partial Tile Matrix
open FA4Causal (Dots)
open FA4Causal.V (halfOf)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {B : Block c} {s : S.Thread}
  {i e j seed : Nat} {g : Groups H}

def DotsAt (H : History c S p f a) (B : Block c) (s : S.Thread)
    (i e : Nat) (g : Groups H) :=
  let Z := Soft.actual H s B
  let V := fun j m => Partial.column c f.ℓ B.b B.h e (Partial.start (high c B.b B.s) j + m)
  ∀ j < Soft.size B, ∀ d < 4, ∀ acc : Nat,
    (if j+d=0 then acc=0 else H.X.rv (g.pv j d).acc = .num acc) →
    Dots (fun k => halfOf (Z.cell j) (16*d+k)) (fun k => V j (16*d+k))
      (bits acc (32*(128*(i%128)+e)) 32) (bits (g.pv j d).packed (32*(128*(i%128)+e)) 32)

theorem DotsAt.product (dots : DotsAt H B s i e g) (hj : j<Soft.size B)
    (start : ∃ acc, (if j=0 then acc=0 else H.X.rv (g.pv j 0).acc=.num acc) ∧
       bits acc (32*(128*(i%128)+e)) 32=seed)
    (later : ∀ d<3, ∃ acc, H.X.rv (g.pv j (d+1)).acc=.num acc ∧
       bits acc (32*(128*(i%128)+e)) 32=bits (g.pv j d).packed (32*(128*(i%128)+e)) 32) :
    Products 4 (halfOf ((Soft.actual H s B).cell j))
      (fun m => Partial.column c f.ℓ B.b B.h e (Partial.start (high c B.b B.s) j + m))
      seed (bits (g.pv j 3).packed (32*(128*(i%128)+e)) 32) := by
  refine ⟨fun d => if d=0 then seed else
    bits (g.pv j (d-1)).packed (32*(128*(i%128)+e)) 32,rfl,rfl,?_⟩
  rintro (_|d) hd
  · obtain ⟨v,read,rfl⟩ := start
    exact dots j hj 0 hd v read
  obtain ⟨v,read,cell⟩ := later d (by omega)
  have dot := dots j hj (d+1) hd v (by rw [if_neg (by omega)]; exact read)
  rw [cell] at dot
  exact dot

end Lachesis.FA4SplitContext.Corr.Fix.Block
#print axioms Lachesis.FA4SplitContext.Corr.Fix.Block.DotsAt.product
