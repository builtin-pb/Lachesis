import Kernels.FA4Backward.Main.ComputeValueSeries
import Kernels.FA4Backward.Main.ComputeValueOrder
import Kernels.FA4Backward.Main.ComputeValueFactors
import Kernels.FA4Backward.Main.ComputeValueInputs
import Kernels.FA4Backward.Main.ComputeValueCoords

/-! # dQ from both ranks of dS and the selected K feature -/

namespace Lachesis.Backward.Main.Issuer.Elected
open Front Setup
open Compute (Logged)
open Product.Issued (Linked)

set_option maxHeartbeats 1600000
set_option maxRecDepth 12288

variable {S : Launches} {D : Setup S} {H : History S} {t : S.Thread}
  {pos : Nat → Nat} {y : Cell} {p j m : Nat} {C : Logged D H} {T : Table}

theorem query_piece (h : Elected D H t pos) (all : S.prog.Executes H.runs H.X)
    (cf : Confined D.c D.A.ℓ H.X) (stored : C.Stored T)
    (hy : y.Valid D.c) (hx : y.x = .q) (hp : p ∈ labels D.c y)
    (hj : j < 2) (rank : j = y.i%32/16) (idx : block t+j = writer D.c y p)
    (hm : m < work D t) (turn : m = y.i/32-firstQuery D.c (256*p)/32)
    (edges : Linked (n:=2) (fun _ hs _ hi => h.query all hj hm hs hi))
    (src : ∀ s (hs : s < 2) i (hi : i < 8),
      C.Across (h.query all hj hm hs hi) m s i ∧ (h.query all hj hm hs hi).Cols .kt m 0) :
    Partial D.c D.A.ℓ T y p
      ((h.query all hj hm (by decide : 1 < 2) (by decide : 7 < 8)).result
        (4*(y.i%16)+y.h%4) y.e) := by
  have hl := hy.2.2.2
  have hr : 4*(y.i%16)+y.h%4 < 64 := by omega
  obtain ⟨_,_,batch,head,row,label⟩ := query_coords hy hx hp (t:=t) (by rwa [← rank])
  rw [← turn,← rank] at row
  refine edges.partial_result (t:=t) (d:=64) (m:=128) T y p (by decide) hr hl
    (by rw [depth,ite_eq_left hx]) (fun _ _ _ _ => ⟨rfl,rfl,rfl,rfl⟩) ?_
  intro s hs i hi
  obtain ⟨direct,cols⟩ := src s hs i hi
  obtain ⟨u,hu,bu,col⟩ := cols (y.e/64) (by omega)
  have seen := (h.query all hj hm hs hi).seen
  refine Product.Issued.query_args (h.query all hj hm hs hi) T
    (s:=s) (i:=i) (m:=m) (r:=4*(y.i%16)+y.h%4) hx batch head row label ?_ ?_
  · exact direct.row all stored h.even hm hj hi hs rfl rfl _ hr
  exact Product.Observed.dq_cols (q:=s) (acc:=if i=0 then s != 0 else true)
    seen h.active hu h.even bu (Compute.tile_lt hm) hi all cf hs col hl

end Lachesis.Backward.Main.Issuer.Elected
#print axioms Lachesis.Backward.Main.Issuer.Elected.query_piece
