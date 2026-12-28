import Kernels.FA4SplitContext.MatrixRingOperand
import Kernels.FA4SplitContext.CombineRun

/-! # The K,V reader on the complete product trace

Use the leader's own numbering for the complete script. The segment
bound and the issuing run come from the same visible lane. No equality
between independently chosen numbering functions is needed. -/
namespace Lachesis.FA4SplitContext.Tile.Matrix
open Front Flow Exec Prepare
open Dispatch (Location Record)
open Corr.Fix (Block)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {B : Block c}

theorem Leader.reader (L : Leader H B t)
    (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
    (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t)
    (owner : c.owner B.b (256*B.m) B.h B.s=t.2.1.val)
    (pt : H.Present t) :
    ∃ M : Reader H B t, M.pos=L.pos ∧
      ∀ ⦃i y⦄, (visit (S.prog.env t) (S.prog.env t).lane t.2.1.val 0 0
        (iterations c t.2.1.val B.b))[i]?=some y →
      Combine.Point M.path (L.pos i) (Leader.base c p t B.b+i) := by
  obtain ⟨l,hx,⟨A⟩⟩ := Matrix.reader F D G R L.lane.1 owner
  have same := Corr.Fix.Overlay.elected A.lane.1 L.lane.1 hx A.lane.2.2 L.lane.2.2 A.won L.won
  subst l
  obtain ⟨bound,run,post⟩ := A.ok.issued pt
  let P : Combine.Path H t (working c p f t B.b) A.state (108+259*iterations c t.2.1.val B.b+455) :=
    ⟨H.runs t,[],working c p f t B.b,[],by simp,by simp,bound,L.along,
      .inl ⟨rfl,run,post.imp_right fun h => ⟨rfl,h.2⟩⟩⟩
  let M : Reader H B t :=
    ⟨owner,L.lane,L.won,_,P,fun _ _ _ => le_rfl,F,D,G,R⟩
  exact ⟨M,rfl,fun {_ _} get => .inl ⟨(List.getElem?_eq_some_iff.mp (L.get get)).1,rfl⟩⟩

end Lachesis.FA4SplitContext.Tile.Matrix
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Leader.reader
