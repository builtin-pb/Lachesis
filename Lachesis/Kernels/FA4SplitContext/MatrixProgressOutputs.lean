import Kernels.FA4SplitContext.MatrixProgressVisible
import Kernels.FA4SplitContext.MatrixProgressReady
import Kernels.FA4SplitContext.CorrOverlayFinal

/-! # Visible score and accumulator commits, and the frontier of reuse -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Progress
open Front Flow Prepare Exec
open Dispatch (Location Record)
open Corr.Fix (Block turns)
open Soft.Feed (MatrixLane UnitAt Commit Port)
open Leader (base)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {σ : Stall c S p f a} {t u l : S.Thread} {B : Block c}
  {h j i pc : Nat}

namespace Drive
variable (A : Drive σ B t)
include A

theorem scores (hj : j<Soft.size B) (awake : Awake σ t B (cursor j)) :
    ∀ h < 2, Scores σ.H t.2.1.val h (j+1) := by
  intro h hh k hk
  have fit : k≤Soft.size B-1 := by omega
  have le : scoreRank h k ≤ cursor j := by unfold scoreRank cursor;split_ifs <;> omega
  have site : Picking B t (scoreRank h k) (Index.post h k) (96+8*h) :=
    Election.score _ _ hh fit
  obtain ⟨done,v,q,e,post⟩ := A.visible site awake le
  have pt : Combine.Point A.main.path (A.main.pos (Index.post h k))
      (base c p t B.b+Index.post h k) := .inl ⟨done,rfl⟩
  exact ⟨e,t,_,v,q,A.main.lane,A.main.won,Posts.ordinal A.main hh (by omega) pt,post⟩

theorem paid (awake : Awake σ t B (cursor (Soft.size B-1)+12)) :
    ∀ h < 2, ∃ e, Corr.Fix.Overlay.Signal σ.H t.2.1.val h e := by
  intro h hh
  have site : Picking B t (cursor (Soft.size B-1)+(7+4*h))
      (40+62*(Soft.size B-1)+(19+13*h)) (160+8*h) := Election.final_ _ _ _ hh
  obtain ⟨_,v,q,e,post⟩ := A.visible site awake (by omega)
  exact ⟨e,t,q,_,v,A.bank.launch,rfl,A.main.lane.2.2,post.issuer,post.event⟩

theorem future (hh : h<2) {z : σ.H.E} (sent : Commit σ.H t.2.1.val h j z) :
    j<Soft.size B ∧ A.main.Done (Index.post h j) ∧
      ∃ v q, UnitAt σ.H t (A.main.pos (Index.post h j)) (shared t.2.1.val (96+8*h) 8) v q z := by
  obtain ⟨u,i,v,q,lane,won,num,post⟩ := sent
  have eq := A.main.lane_eq lane.1 lane.2.1 lane.2.2 post.issuer post.source (by simp)
  subst u
  obtain ⟨d,y,pt,_⟩ := Combine.at_point A.main.path (A.main.ok.seen post.issuer)
    post.source (by simp)
  obtain ⟨k,hk,rfl⟩ := Posts.recorded A.main hh pt post.source
    (by simp [Soft.Feed.commits,Access.signal])
  have eq : k=j := (Posts.ordinal A.main hh hk pt).symm.trans num
  rw [←eq]
  obtain ⟨_,get⟩ := Index.post_at (S.prog.env t) t.2.1.val (n:=Soft.size B-1) hh (j:=k) (by omega)
  obtain ⟨done,rfl⟩ := A.main.reached pt (A.main.get get) post.source trivial
  exact ⟨hk,done,v,q,post⟩

theorem no_score {fp : List Location} {odd : Bool}
    (lane : MatrixLane t.2.1.val u) (pend : Pending σ u (working c p f u B.b) i)
    (get : (working c p f u B.b)[i]?=some (Tile.observe pc fp odd)) (hh : h<2)
    (early : j<Soft.size B → meetings ((working c p f u B.b).take i) < shift c B.b + scoreRank h j) :
    ¬∃ z, Commit σ.H t.2.1.val h j z := by
  rintro ⟨z,sent⟩
  obtain ⟨hj,done,v,q,post⟩ := A.future hh sent
  have site : Picking B t (scoreRank h j) (Index.post h j) (96+8*h) :=
    Election.score _ _ hh (by omega)
  exact A.prevents lane pend get site (early hj) done post

end Drive
end Lachesis.FA4SplitContext.Tile.Matrix.Progress
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Progress.Drive.no_score
