import Kernels.AllReduce.Meet.Push
import Kernels.AllReduce.Meet.Norm
import Kernels.AllReduce.CountOfPlans

/-! # Only the two norm barriers touch a barrier word -/

namespace Lachesis.AllReduce
open Front

variable {S : Launches} {C : Calls} {H : History S C} {P : ∀ t, H.Prefix t}

theorem Meet.Slide.cell {t : S.Thread} {rc : Record} {l : Location}
    (h : Slide (S:=S) t rc) (hit : touches rc l) :
    ∃ m, l = (S.prog.env t).meet full m := by
  obtain ⟨m,b,x,y,-,-,-,rfl⟩ := h
  refine ⟨m,?_⟩
  unfold Norm.exchange at hit
  split at hit <;> simp [StepOut.fail,Norm.rendezvous,touches] at hit <;> tauto

theorem History.bar_cases (K : History.PushPlans P) (N : History.NormPlans P)
    (t : S.Thread) (i : Nat) (hi : i < (P t).cut) {o c b}
    (hit : touches ((P t).recd i) (o, .bar c b)) :
    Poll.Quiet ((P t).recd i) ∨ ∃ hn : 8 ≤ t.1.val%16,
      i = entry t.1.val+48 ∨ i = Norm.atSync t.2.2.val ((N t hn).saveAt+61+15) := by
  have off (h : Meet.other ((P t).recd i)) : False := Bool.false_ne_true (Meet.other_cell h hit)
  rcases lt_or_ge (t.1.val%16) 8 with hp|hn
  · exact .inl ((Meet.push (K t hp) (hi.trans_le ((P t).upper (K t hp).walk))).resolve_left off)
  let n := N t hn
  cases Meet.classify n rfl (hi.trans_le ((P t).upper (n.front.join n.back))) with
  | plain h => exact (off h).elim
  | poll h => exact .inl (n.result.quiet _ _ h)
  | count h _ => exact .inr ⟨hn,.inl h⟩
  | sync h _ => exact .inr ⟨hn,.inr h⟩
  | store _ _ eq => rw [eq] at hit; simp [Norm.subtotal,writeVec,sharedVec,sharedBytes,touches] at hit
  | fetch _ _ eq => rw [eq] at hit; simp [Norm.fetched,readVec,sharedVec,sharedBytes,touches] at hit
  | slide h =>
    obtain ⟨m,eq⟩ := h.cell hit
    simp [History.meet] at eq

end Lachesis.AllReduce
