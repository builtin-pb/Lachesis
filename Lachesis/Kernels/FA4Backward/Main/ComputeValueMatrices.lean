import Kernels.FA4Backward.Main.ComputeValueScore
import Kernels.FA4Backward.Main.ComputeValueInputs
import Kernels.FA4Backward.Main.ComputeValueSeries
import Kernels.FA4Backward.Main.ComputeValueTerms

/-! # The products feeding a probability and its derivative

Each row comes from a loader in the key rank. The two column
reads come from the two loaders, selected by the high bit of
the packed query coordinate. -/

namespace Lachesis.Backward.Main.Issuer.Elected
open Front Setup
open Compute (Producer element)
open FA4Causal (Eight)
open Product.Issued (Consecutive)

set_option maxHeartbeats 1600000
set_option maxRecDepth 12288

variable {S : Launches} {D : Setup S} {H : History S}
  {t : S.Thread} {pos : Nat → Nat} {j : Nat}

theorem score_data (h : Elected D H t pos) (all : S.prog.Executes H.runs H.X)
    (cf : Confined D.c D.A.ℓ H.X) (p : Producer D) (hj : j < 2)
    (rank : block p.t = block t+j) (hs : p.i < work D t)
    (edges : Consecutive (fun i (hi : i < 8) => h.score all hj hs hi))
    (src : ∀ i (hi : i < 8),
      (h.score all hj hs hi).Rows .k p.i (i/4) ∧ (h.score all hj hs hi).Cols .q p.i (i/4)) :
    let b := Load.batch D p.t
    let a := element D p.t p.i p.g p.j
    Eight (input D.c D.A.ℓ .k b (a.h/8) a.j) (input D.c D.A.ℓ .q b a.h a.i) 0
      ((h.score all hj hs (by decide : 7 < 8)).result (tid p.t%128) p.column) := by
  intro b a
  refine edges.score (t:=t) (d:=0) _ _ (by omega) p.column_lt
    (fun _ _ => ⟨rfl,rfl,rfl,rfl⟩) ?_
  intro i hi
  obtain ⟨⟨u,hu,bu,row⟩,cols⟩ := src i hi
  have lt := p.column_lt
  obtain ⟨v,hv,bv,col⟩ := cols (p.column/64) (by omega)
  have seen := (h.score all hj hs hi).seen
  refine Product.Issued.score_args (h.score all hj hs hi) .k .q p (i:=i)
    h.even hj rank ?_ ?_
  · exact Product.Observed.score_rows (f:=.k) (b:=1024) (d:=0)
      seen h.active hu h.even bu hj (Compute.tile_lt hs) hi all cf (.inl rfl)
      row (by omega : tid p.t%128 < 128)
  exact Product.Observed.score_cols (f:=.q) (a:=17408) (d:=0)
    seen h.active hv h.even bv (Compute.tile_lt hs) hi all cf (.inl rfl) col lt

theorem gv_data (h : Elected D H t pos) (all : S.prog.Executes H.runs H.X)
    (cf : Confined D.c D.A.ℓ H.X) (p : Producer D) (hj : j < 2)
    (rank : block p.t = block t+j) (hs : p.i < work D t)
    (edges : Consecutive (fun i (hi : i < 8) => h.gv all hj hs hi))
    (src : ∀ i (hi : i < 8),
      (h.gv all hj hs hi).Rows .v p.i (i/4) ∧ (h.gv all hj hs hi).Cols .gt p.i (i/4)) :
    let b := Load.batch D p.t
    let a := element D p.t p.i p.g p.j
    Eight (input D.c D.A.ℓ .v b (a.h/8) a.j) (input D.c D.A.ℓ .g b a.h a.i) 0
      ((h.gv all hj hs (by decide : 7 < 8)).result (tid p.t%128) p.column) := by
  intro b a
  refine edges.score (t:=t) (d:=256) _ _ (by omega) p.column_lt
    (fun _ _ => ⟨rfl,rfl,rfl,rfl⟩) ?_
  intro i hi
  obtain ⟨⟨u,hu,bu,row⟩,cols⟩ := src i hi
  have lt := p.column_lt
  obtain ⟨v,hv,bv,col⟩ := cols (p.column/64) (by omega)
  have seen := (h.gv all hj hs hi).seen
  refine Product.Issued.score_args (h.gv all hj hs hi) .v .g p (i:=i)
    h.even hj rank ?_ ?_
  · exact Product.Observed.score_rows (f:=.v) (b:=115712) (d:=256)
      seen h.active hu h.even bu hj (Compute.tile_lt hs) hi all cf (.inr rfl)
      row (by omega : tid p.t%128 < 128)
  exact Product.Observed.score_cols (f:=.gt) (a:=50176) (d:=256)
    seen h.active hv h.even bv (Compute.tile_lt hs) hi all cf (.inr rfl) col lt

end Lachesis.Backward.Main.Issuer.Elected
#print axioms Lachesis.Backward.Main.Issuer.Elected.score_data
#print axioms Lachesis.Backward.Main.Issuer.Elected.gv_data
