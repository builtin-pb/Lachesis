import Kernels.FA4Backward.Main.ComputeValueRecorded
import Kernels.FA4Backward.Main.ComputeValueMatrices
import Kernels.FA4Backward.Main.ComputeValueLast

/-! # Sources at one score-producing lane

The remaining obligations identify the supplying copies, consecutive
MMA read-from edges and the two terminal tensor loads. All arithmetic,
including the input and output coordinates, follows from the events. -/

namespace Lachesis.Backward.Main.Compute.Logged
open Front Setup
open Issuer (Elected)
open Product.Issued (Consecutive)

set_option maxHeartbeats 1600000
set_option maxRecDepth 12288

variable {S : Launches} {D : Setup S} {H : History S} {j : Nat}
  {C : Logged D H} {all : S.prog.Executes H.runs H.X}

def ReadFrom (C : Logged D H) (p : Producer D) (x : Product.Issued D H j) (d : Nat) : Prop :=
  let l : Place := (some 1,.cell (block p.t) (tid p.t%128) (256*d+p.column))
  ∀ o e v, H.X.ev o = .own p.t (p.t,C.pos p (p.readSite d)) 0 (.issue .tcLd) →
    H.X.ev e = .unit o ⟨[l],.read .weak (.feed .tmem) v⟩ →
    ∀ w z, H.X.ev w = .unit x.o ⟨outFp x.t j x.p.x,.write .weak z⟩ → H.X.rf w l e

def ScoreEdges (C : Logged D H) (all : S.prog.Executes H.runs H.X) : Prop :=
  ∀ (p : Producer D) t pos (h : Elected D H t pos) j (hj : j < 2),
    block p.t = block t+j → ∀ hs : p.i < work D t,
    Consecutive (fun _ hi => h.score all hj hs hi) ∧
    Consecutive (fun _ hi => h.gv all hj hs hi) ∧
    C.ReadFrom p (h.score all hj hs (by decide : 7 < 8)) 0 ∧
    C.ReadFrom p (h.gv all hj hs (by decide : 7 < 8)) 1 ∧
    ∀ i (hi : i < 8),
      ((h.score all hj hs hi).Rows .k p.i (i/4) ∧ (h.score all hj hs hi).Cols .q p.i (i/4)) ∧
      ((h.gv all hj hs hi).Rows .v p.i (i/4) ∧ (h.gv all hj hs hi).Cols .gt p.i (i/4))

theorem ScoreEdges.sources (edge : C.ScoreEdges all) (hc : S.prog.Complete H.runs)
    (cf : Confined D.c D.A.ℓ H.X) (p : Producer D) (pre : C.Prepared p) :
    p.Sources H (C.R p) := by
  obtain ⟨t,pos,root,h⟩ := Issuer.sender p.active all hc
  have hj : block p.t%2 < 2 := by omega
  have rank : block p.t = block t+block p.t%2 := by omega
  have pair := (Load.peer_indices D h.even rank hj).2.2.2
  have hs : p.i < work D t := by rw [work,firstTile,← pair]; exact p.turn
  obtain ⟨kq,vg,x,y,src⟩ := edge p t pos h _ hj rank hs
  obtain ⟨m,present⟩ := C.present p
  have left := (h.score all hj hs (by decide : 7 < 8)).score_read p
    (C.valid p) all present (by decide : 0 < 2) rank rfl rfl x
  have right := (h.gv all hj hs (by decide : 7 < 8)).score_read p
    (C.valid p) all present (by decide : 1 < 2) rank rfl rfl y
  have a := h.score_data all cf p hj rank hs kq (fun i hi => (src i hi).1)
  have b := h.gv_data all cf p hj rank hs vg (fun i hi => (src i hi).2)
  dsimp only at a b
  rw [← left] at a
  rw [← right] at b
  exact ⟨C.valid p,a,b,pre⟩

end Lachesis.Backward.Main.Compute.Logged
#print axioms Lachesis.Backward.Main.Compute.Logged.ScoreEdges.sources
