import Kernels.FA4SplitContext.SoftFeedSchedule
import Kernels.FA4SplitContext.MatrixGroups
import Kernels.FA4SplitContext.W15All

/-! # The script of the elected lane for an active matrix warp -/
namespace Lachesis.FA4SplitContext.Tile.Matrix
open Front Flow Exec Prepare
open Dispatch (Location Record)
open Corr.Fix (Block)
open Soft.Feed (MatrixLane Commit Received Port)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {B : Block c} {x u j k i d : Nat}

structure Leader (H : History c S p f a) (B : Block c) (t : S.Thread) where
  lane : MatrixLane t.2.1.val t
  won : Soft.lead f t = (S.prog.env t).lane
  length : iterations c t.2.1.val B.b+1 = Soft.size B
  along : Along 0 (working c p f t B.b) (H.runs t)

theorem leader (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
    (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t)
    (exits : ∀ t : S.Thread, t.1.val=1 → ∃ q k e, H.X.ev e=.own t q k .exit)
    (ht : t.1.val=1) (owner : c.owner B.b (256*B.m) B.h B.s=t.2.1.val) :
    ∃ l : S.Thread, l.2.1.val=t.2.1.val ∧ Nonempty (Leader H B l) := by
  let a : Fin 32 := Fin.ofNat 32 (f.ℓ.leader t.2.1.val 12 full)
  obtain ⟨l,hl,eq,tid⟩ := W15.at_lane H ht (l:=384+a.val) (by omega)
  have hw : l.2.2.val/32=12 := by omega
  have win : Soft.lead f l = (S.prog.env l).lane := by
    rw [Soft.lead,eq,hw]
    apply Fin.ext
    rw [Tile.lane]
    change a.val=l.2.2.val%32
    omega
  have ticket := H.contract.decode_owner B.hb B.hm B.hh B.hs
  dsimp only at ticket
  rw [owner,← eq] at ticket
  obtain ⟨_,steps⟩ := H.issued.1 l
  obtain ⟨P⟩ := segment (issued_live H hl hw B.hb ticket.1 ticket.2.1) steps
  have ok := exact_live F D G R hl hw (handles F _) B.hb ticket.1 ticket.2.1 P
  obtain ⟨L⟩ := (ok.complete (exits _ hl)).2
  refine ⟨l,eq,⟨⟨⟨hl,rfl,hw⟩,win,?_,L⟩⟩⟩
  rw [iterations,ticket.2.2.2.2]
  have run := (Partial.limits H.contract B.hb B.hs).1
  change Soft.size B-1+1=Soft.size B
  unfold Soft.size
  omega

namespace Leader

noncomputable def base (c : FA4SplitContext.Call) (p : Launched) (t : S.Thread) (b : Nat) :=
  (opening c p t ++ choices (S.prog.env t) c (params t) b ++ offsets c (words c p.ℓ) b).length

noncomputable def pos (L : Leader H B t) (i : Nat) :=
  L.along.pos (base c p t B.b + i)

theorem strict (L : Leader H B t) : StrictMono L.pos :=
  fun _ _ h => L.along.strict (Nat.add_lt_add_left h _)

theorem fits (L : Leader H B t) (hj : j<Soft.size B) :
    j ≤ iterations c t.2.1.val B.b := by rw [← L.length] at hj; exact Nat.le_of_lt_succ hj

theorem get (L : Leader H B t) {y : Entry Location}
    (at_ : (visit (S.prog.env t) (S.prog.env t).lane t.2.1.val 0 0
      (iterations c t.2.1.val B.b))[i]?=some y) :
    (working c p f t B.b)[base c p t B.b+i]?=some y := by
  have win := L.won
  unfold Soft.lead at win
  rw [working,win,base,List.append_assoc,List.append_assoc,
    List.getElem?_append_right (Nat.le_add_right _ _)]
  rw [Nat.add_sub_cancel_left,List.getElem?_append_left (List.getElem?_eq_some_iff.mp at_).1]
  exact at_

theorem step (L : Leader H B t) {y : Entry Location}
    (at_ : (visit (S.prog.env t) (S.prog.env t).lane t.2.1.val 0 0
      (iterations c t.2.1.val B.b))[i]?=some y) :
    ∃ m r, (H.runs t)[L.pos i]?=some r ∧ y.shape m r := by
  obtain ⟨r,hr,sh,_⟩ := L.along.visit (L.get at_)
  exact ⟨_,_,hr,sh⟩

theorem number (L : Leader H B t) {w : Soft.Feed.Port} (hu : u<2) (hw : w≠.score) :
    Soft.Feed.count H t t.2.1.val u w (L.along.pos (working c p f t B.b).length) =
      (Soft.size B,Soft.size B) := by
  have tot := (Soft.Feed.live_counts hu hw).total L.along
  simpa only [Soft.Feed.sent,L.won,if_true,L.length] using tot

end Leader
end Lachesis.FA4SplitContext.Tile.Matrix
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.leader
