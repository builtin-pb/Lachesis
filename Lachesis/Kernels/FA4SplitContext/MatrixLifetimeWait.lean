import Kernels.FA4SplitContext.MatrixCellRelease
import Kernels.FA4SplitContext.MatrixLifetime
import Kernels.FA4SplitContext.CorrVerified
import Kernels.FA4SplitContext.SoftRegion
import Kernels.FA4SplitContext.FProtectedGraph
import Kernels.FA4SplitContext.FVisitLane

/-! # Both kinds of lane wait meet at the advertised instruction

A waiting prefix already excludes refused meetings. In an all-present
prefix each of the 32 offers is governed by the same table. -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Tensor
open Front Flow Exec Prepare
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {s z : State} {r : Record}
  {x i j k m n q pc row col : Nat} {o : Offer} {ins : Offers}
  {e w d : H.E} {y : Ev Location}

namespace Seat

theorem numeric (F : Frame H) : Numeric H := by
  apply Numeric.numeric F
  apply cells_numeric F
  rcases F.mode with all|cut
  · exact .inr all
  exact .inl (fun _ _ _ _ _ _ _ => cut _ _ _)

theorem guides (F : Frame H) (E : W15.Election H) (U : H.Units)
    (ht : t.1.val = 1) (lane : t.2.2.val < 384) :
    ∃ K, Guided H t.2.1.val (t.2.2.val/32) K := by
  obtain ⟨G,D,R⟩ := W15.inputs F E
  have N := numeric F
  rcases lt_or_ge t.2.1.val (c.tickets c.batch) with live|idle
  · obtain ⟨B,owner⟩ := Soft.live_block H live
    rcases lt_or_ge t.2.2.val 256 with soft|corr
    · refine ⟨Soft.timetable t B,?_⟩
      intro u hu hx hw
      obtain ⟨z,⟨P⟩⟩ := Soft.path H hu (by omega) B (owner.trans hx.symm) (Soft.actual H u B)
      refine ⟨_,_,_,P,?_⟩
      unfold Soft.timetable
      rw [←hw]
      exact Soft.guide F D G R N U hu (by rw [hx]; exact live) P
    open Corr.Fix in
      refine ⟨Block.schedule (t.2.2.val/32) (Block.allOffers H B t),?_⟩
    intro u hu hx hw
    have group : u.2.2.val/128=2 := by omega
    obtain ⟨st,⟨P⟩⟩ := Corr.Fix.Block.path H hu group B (Corr.Fix.Block.factors H B u)
      (Corr.Fix.Block.finals H B u) (Corr.Fix.Block.packed H B u) (owner.trans hx.symm)
    refine ⟨_,_,_,P,?_⟩
    rw [← hw,← Corr.Fix.Block.same_offers H B (hu.trans ht.symm) hx hw]
    exact Corr.Fix.Block.offer_table F D G R hu (by omega)
      ⟨N,U,hu,fun _ h => Corr.Fix.Block.trace_active group h⟩ rfl
  rcases lt_or_ge t.2.2.val 256 with soft|corr
  · refine ⟨Soft.calendar c (t.2.2.val/32) 0 0,?_⟩
    intro u hu hx hw
    obtain ⟨z,⟨P⟩⟩ := Soft.standby_path H hu (by omega) (by omega)
    exact ⟨_,_,_,P,by rw [←hw]; exact Soft.idle_guide F D hu P⟩
  refine ⟨Corr.Fix.Block.idleTable c (t.2.2.val/32),?_⟩
  intro u hu hx hw
  obtain ⟨st,⟨P⟩⟩ := Corr.Fix.standby_path H hu (by omega) (by omega)
  refine ⟨_,_,_,P,?_⟩
  rw [← hw]
  exact Corr.Fix.Block.idle_guide F D hu

theorem agreed (F : Frame H) (E : W15.Election H) (U : H.Units)
    (ht : t.1.val = 1) (lane : t.2.2.val < 384)
    (hr : (H.runs t)[i]? =
      some (AllReduce.refused ((S.prog.env t).meet full s.meets) ⟨s.pc,0⟩ ins))
    (vis : H.Visible t i (AllReduce.refused ((S.prog.env t).meet full s.meets) ⟨s.pc,0⟩ ins)) :
    MeetOk s ins := by
  rcases F.mode with all|cut
  swap
  · exact (cut _ _ _ hr (vis (k:=0) (j:=0) rfl)).elim
  obtain ⟨K,G⟩ := guides F E U ht lane
  have chosen := G.selected F (.inl all) (m:=s.meets) t ht rfl rfl
  have mark : ownAt H.runs t i 0 0 =
      some (.meet ((S.prog.env t).meet full s.meets) ⟨s.pc,0⟩ ins) := by rw [ownAt,hr];rfl
  obtain ⟨_,here⟩ := all t mark
  have same := congrArg Offer.site (chosen rfl rfl rfl mark ⟨_,_,_,here⟩)
  simp only [MeetOk,Offers.all,List.all_eq_true]
  intro k _
  cases seen : ins k with
  | none => rfl
  | some o =>
    obtain ⟨u,m,j,l,zs,raw,_⟩ := (H.issued.2.1 _ _ _ _ _ _ _ mark k o).mp seen
    obtain ⟨hu,hx,hw⟩ := Combine.peer (H:=H) (t:=t) raw
    obtain ⟨_,hv⟩ := all u raw
    have pc := congrArg Offer.site (chosen hu hx hw raw ⟨_,_,_,hv⟩)
    have : o.site = s.pc := pc.trans same.symm
    simp [this]

theorem done_wait (F : Frame H) (E : W15.Election H) (U : H.Units)
    (ht : t.1.val = 1) (lane : t.2.2.val < 384)
    (step : Next (S.prog.env t) s r z)
    (hr : (H.runs t)[i]? = some r) (vis : H.Visible t i r)
    {store : Bool} (line : lineAt s.pc = (none,.tcWait store)) : r.unit = [] ∧
    ∃ w, H.X.ev w = .own t (t,i) 2 (.asyncWait (.tc store)) := by
  have here := (decoded_step H ht step).2.1
  rw [line] at here
  have perform (u : Told) (v : Pick) :
      Instr.step (S.prog.env t) s u v (.tcWait store) =
        meetStep (S.prog.env t) s (.tcWait store) 0 false u v
          [[.asyncWait (.tc store)]] (some s) := rfl
  have can : Can (S.prog.env t) s (.tcWait store) := by
    refine ⟨.all,.all,?_⟩
    rw [perform]
    simp only [meetStep,Instr.mask,show s.val (S.prog.env t) (.imm full) = some full from rfl,
      Option.bind_eq_bind,Option.bind_some,guard,allLanes,↓reduceIte,Option.pure_def]
    exact ⟨_,_,rfl⟩
  obtain ⟨u,d,did⟩ := took here rfl (Combine.Control.real step (can.valid here rfl))
  rw [perform] at did
  simp only [meetStep,Instr.mask,show s.val (S.prog.env t) (.imm full) = some full from rfl,
    Option.bind_eq_bind,Option.bind_some,guard,show full % 2^32 = full from rfl,
    show full.testBit (S.prog.env t).lane = true from allLanes _,
    ↓reduceIte,Bool.and_true,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at did
  rw [← did.1] at hr vis
  cases good : MeetOk s u.ins <;> rw [good] at hr vis
  · exact (Bool.false_ne_true (good.symm.trans (agreed F E U ht lane (s:=s) (ins:=u.ins) hr vis))).elim
  refine ⟨?_,vis (k:=2) (j:=0) rfl⟩
  rw [← did.1,good]
  rfl

end Seat
end Lachesis.FA4SplitContext.Tile.Matrix.Tensor
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Tensor.Seat.done_wait
