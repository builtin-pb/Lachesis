import Kernels.FA4SplitContext.MatrixLifetimeEffects

/-! # Lane transfers report before their arrival at barrier two -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Tensor
open Front Flow Exec Prepare
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {s z : State} {r : Record}
  {x i j k m n q pc row col : Nat} {o : Offer} {ins : Offers}
  {e w d : H.E} {y : Ev Location}

namespace Seat
variable {b : Access Location H.E .unit} {v : Val} {store : Bool}

theorem done_at (F : Frame H) (E : W15.Election H) (U : H.Units)
    (ht : t.1.val = 1) (lane : t.2.2.val < 384) (early : 33 ≤ i)
    (issue : H.X.ev d = .own t (t,i) 0 (.issue (if store then .tcSt else .tcLd)))
    (hr : (H.runs t)[i]? = some r) (raw : Raw r (.issue (if store then .tcSt else .tcLd)) x row col store false)
    (site : Gate.At H x t 1 j) (ev : H.X.ev w = .own t (t,j) 2 (Gate.inc x v)) :
    Done H t store i j := by
  have lt : i < j := by
    rcases lt_trichotomy i j with lt|rfl|gt
    · exact lt
    · obtain ⟨a,b,d,record,_⟩ := site.hit
      cases Option.some.inj (hr.symm.trans record)
      obtain ⟨us,hu,_⟩ := raw.use
      contradiction
    obtain ⟨s,z,pos,next⟩ := Gate.standing F ht issue hr raw.noisy
    have no := pos.past.below j gt _ site.hit
    obtain ⟨_,⟨_,⟨_,_,ok,_⟩|⟨_,_,_,bad,_⟩⟩,_⟩ := raw.action H ht pos.body next
    · rw [gateOpen.rank ok] at no
      omega
    cases store <;> cases bad
  obtain ⟨a,d,z,record,_⟩ := id site.hit
  have nonempty := site.hit.used record ht
  obtain ⟨s',z',atEnd,next⟩ := trace F E U ht ev record (fun q => nonempty (Gate.clean q))
  obtain ⟨wait,u,site',_⟩ := (Gate.step H ht atEnd.gate.body atEnd.gate.regs next).resolve_left nonempty
  have phase := (Gate.selected atEnd.gate.ok site').2.1
  have cold : pending store s'.pc = false ∧ tail s'.pc = false := by
    simp [Gate.visiting,Gate.retired,Gate.syncPC,Nat.beq_eq] at phase
    rcases phase with (h|h)|h|h|h|h <;> rw [h] <;> cases store <;> exact ⟨rfl,rfl⟩
  cases atEnd.given lane lt early hr raw with
  | open_ on_ => rw [cold.1] at on_; contradiction
  | waited _ _ _ on_ => rw [cold.2] at on_; contradiction
  | finished done => exact done

theorem lane_report (F : Frame H) (E : W15.Election H) (U : H.Units)
    (ht : t.1.val = 1) (lane : t.2.2.val < 384)
    (issue : H.X.ev d = .own t (t,i) 0 (.issue (if store then .tcSt else .tcLd)))
    (hr : (H.runs t)[i]? = some r) (raw : Raw r (.issue (if store then .tcSt else .tcLd)) x row col store false)
    (ev : H.X.ev e = .unit d b) (plain : b.op.obj=false)
    (site : Gate.At H x t 1 j) (arr : H.X.ev w = .own t (t,j) 2 (Gate.inc x v)) :
    H.X.ReportedTo e w := by
  obtain ⟨_,_,_,low,_⟩ := Seed.boot F ht issue (by
    intro q h
    cases Option.some.inj (hr.symm.trans h)
    exact raw.noisy)
  obtain ⟨n,l,iw,wf,fa,⟨q,wait⟩,h,fz⟩ := done_at F E U ht lane low issue hr raw site arr
  have done : H.X.ReportedTo e h := Issued.wait_before
    ⟨by rw [issueOf,ev],by rw [asyncOp,issue]⟩ (by rw [obj,acc?,ev]; exact plain)
    wait fz (H.po issue wait (.inl iw)) (H.po wait fz (.inl wf))
  exact done.trans (path_plain (H.po fz arr (.inl fa))
    (.inr ⟨_,_,_,fz⟩) (by rw [tcgen05,arr]; rfl))

end Seat
end Lachesis.FA4SplitContext.Tile.Matrix.Tensor
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Tensor.Seat.lane_report
