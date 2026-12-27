import Kernels.SparseAttention.AnswerDue
import Kernels.SparseAttention.CancelRules

/-! # A scheduler wait cannot be overtaken by the next phase -/

namespace Lachesis.SparseAttention.Stall.Pending
open Front CLC CLC.Clock Shield Exec

variable {k : KLaunch} {d : KDecoded} {S : Stall k d} {t : Thread k}
  {C : Clock S.H S.H.start} {i n : Nat} {b : Bool} {x y : Val} {z : S.E}

private theorem note (w : S.Pending t i 229624 (n+1) x y z) (h : C.Hit t i n 4)
    {q : S.H.E} (wait : (C.plan t.1).wait true (n+1) q) : False := by
  obtain ⟨_,_,mark⟩ := h.rec_
  have ht : Reader t := by cases mark; assumption
  obtain ⟨u,j,e,hc,seat,_⟩ := from_seat wait (n := n) (by omega) (chair_bound ht)
  generalize eq : chair t = s at seat
  cases seat with
  | note hu ack he =>
    obtain rfl := chair_unique ht hu (Fin.ext hc.symm) eq
    obtain ⟨l,lt,h4⟩ := ack.toSite.previous (n := n) (p := 4) (by decide) (.inl le_rfl)
      (by have := ack.last (by decide); omega)
    obtain rfl := h.unique h4
    obtain ⟨_,_,_,_,_,ev⟩ := prior (.wait h) lt rfl he
    exact w.absent ev

theorem missing_scheduler (w : S.Pending t i (offset b) n x y z) (h : C.Due t i b n) :
    ¬ (C.plan t.1).Filled b n := by
  intro full
  cases h with
  | @ready n hw h =>
    have ht : Reader t := by unfold Reader wp ln; omega
    obtain ⟨e,u,j,hc,seat⟩ := full (chair t) (chair_bound ht)

    generalize eq : chair t = s at seat
    cases seat with
    | note hu ack he =>
      obtain rfl := chair_unique ht hu (Fin.ext hc.symm) eq
      obtain ⟨l,lt,h0⟩ := ack.toSite.previous (n := n) (p := 0) (by decide) (.inr hw)
        (by have := ack.last (by decide); omega)
      obtain rfl := h.unique h0
      obtain ⟨_,_,_,_,_,ev⟩ := prior (.ready hw h) lt rfl he
      exact w.absent ev
  | @wait n h =>
    obtain ⟨e,u,j,hc,seat⟩ := full 0 (show 0 < (mode false).slots by decide)
    cases seat with
    | pledge hw pledge he =>
      obtain ⟨l,lt,h0⟩ := pledge.toSite.previous (n := n+1) (p := 0) (by decide) (.inr hw)
        (by have := pledge.last (by decide); omega)
      obtain ⟨q,hq,_⟩ := prior (.ready hw h0) lt hc he
      exact note w h hq

end Lachesis.SparseAttention.Stall.Pending

