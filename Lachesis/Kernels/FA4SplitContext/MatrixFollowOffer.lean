import Kernels.FA4SplitContext.MatrixFollow
import Proofs.Kit.Warp.Later

/-! # Reading the instruction and meeting count of an issued offer -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Tensor
open Front Flow
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {s z : State} {r : Record}
  {i j k m n q pc : Nat} {o : Offer} {ins : Offers}

namespace Follow
variable {l : Location}

private theorem real (H : History c S p f a) (ht : t.1.val = 1)
    (h : Valid (S.prog.env t) s r z) (meet : Warp.MeetR r l o ins) :
    s.pc = o.site ∧ ∃ s' u v, ∃ r' : Record, ∃ z', r'.unit = r.unit ∧
      Instr.step (S.prog.env t) s' u v (lineAt s.pc).2 = some (r',z') := by
  obtain ⟨_,_,code,facts⟩ := Warp.stepFacts h
  obtain ⟨_,true_,_,pc,_⟩ := facts.meet _ _ _ meet
  obtain ⟨u,v,step⟩ := took code true_ h
  refine ⟨pc.symm,s,u,v,r,z,rfl,?_⟩
  rw [(line_of H ht code).2]
  exact step

theorem issued (H : History c S p f a) (ht : t.1.val = 1)
    (step : Next (S.prog.env t) s r z) (meet : Warp.MeetR r l o ins) :
    s.pc = o.site ∧ ∃ s' u v, ∃ r' : Record, ∃ z', r'.unit = r.unit ∧
      Instr.step (S.prog.env t) s' u v (lineAt s.pc).2 = some (r',z') := by
  rcases step with h|fail
  · exact real H ht h meet
  cases fail with
  | error => simp [Warp.MeetR,Warp.fail_at] at meet
  | @unset _ _ r' _ full _ _ _ _ h _ =>
    exact real H ht (r:=r') (s:={s with regs:=full}) h (l:=l) (o:=o) (ins:=ins)
      (by simpa [Warp.MeetR,Warp.fail_at] using meet)

theorem numbered (step : Next (S.prog.env t) s r z)
    (meet : Warp.MeetR r ((S.prog.env t).meet full m) o ins) :
    s.meets = m := by
  obtain ⟨_,eq,_⟩ := AllReduce.Meet.advance step meet
  simp only [History.meet,Prod.mk.injEq,Loc.meet.injEq] at eq
  exact eq.2.2.2.2.symm

theorem prior (H : History c S p f a) {j' k' o' ins'}
    (left : ownAt H.runs t i k q = some (.meet ((S.prog.env t).meet full m) o ins))
    (right : ownAt H.runs t j k' j' = some (.meet ((S.prog.env t).meet full n) o' ins'))
    (lt : m < n) : i < j := by
  rcases lt_trichotomy i j with earlier|rfl|late
  · exact earlier
  · obtain ⟨_,run⟩ := H.issued.1 t
    obtain ⟨r,hr,raw⟩ := Option.bind_eq_some_iff.mp left
    obtain ⟨_,_,_,next,_⟩ := Dispatch.issues_at run hr
    rw [ownAt,hr,Option.bind_some] at right
    have h := numbered next (o:=o) (ins:=ins) (m:=m) ⟨k,q,raw⟩
    have h' := numbered next (o:=o') (ins:=ins') (m:=n) ⟨k',j',right⟩
    omega
  exact (lt.asymm (Combine.ordered H right left late)).elim

end Follow
end Lachesis.FA4SplitContext.Tile.Matrix.Tensor
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Tensor.Follow.prior
