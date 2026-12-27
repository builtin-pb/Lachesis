import Kernels.SparseAttention.Guide

/-! # A warp agrees on its next site, even at a stall

Induct on the number of earlier meetings. The issuing lanes may be at
different instructions in their own loops. Only earlier meetings must
have passed to know what a lane offers here. -/

namespace Lachesis.SparseAttention.History
open Front Warp CLC

variable {k : KLaunch} {d : KDecoded} {t u : Thread k} {H : History k d}
    {i j m n p q : Nat} {r : Rec} {l : Loc} {o : Offer} {ins : Offers}
    {cs : List Call} {tree : Tree}

theorem Guide.give (g : H.Guide t i m p (cs.drop m) tree) (hc : H.Cursor t i m tree)
    (count : ((H.runs t).take i).countP (receipt t.1) = p)
    (le : i ≤ n) (hr : (H.runs t)[n]? = some r) (hx : MeetR r (.meet t.1 (wp t) full (H.st t n).meets) o ins)
    (past : H.Past t n)
    (prior : ∀ j < (H.st t n).meets, H.PastOffers t j (agrees cs[j]?)) :
    agrees cs[(H.st t n).meets]? (env k d t).lane o := by
  generalize e : n-i = len
  induction len using Nat.strong_induction_on generalizing i m p tree with
  | ind len ih =>
    cases tree with
    | done => exact (meet_visible hx (hc.done_empty le hr)).elim
    | ask a next =>
      obtain ⟨j,x,lo,hi,silent,cnt,hj,node,more⟩ := hc.seek le hr (meet_visible hx)
      have at_ : H.AtStep t i m p a j x :=
        ⟨lo,past.mono hi,(receipt_skip lo silent).trans count,hj,node⟩
      obtain ⟨hit,give,check,tail⟩ := g.ask at_
      have drop : (cs.drop m).head? = cs[m]? := by simp
      rcases hi.eq_or_lt with eq|lt
      · subst j
        obtain rfl := Option.some.inj (hr.symm.trans hj)
        rw [cnt,← drop]
        apply give _ _; rwa [cnt] at hx
      have good := check (past j lt) fun ne => by
        rw [drop]
        have grows := H.counts hj (hit ne)
        have after := H.monotone (i := j+1) (j := n) lt (List.getElem?_eq_some_iff.mp hr).1.le
        exact @prior m (by omega)
      have rest := tail (past j lt) good
      rw [List.drop_drop] at rest
      exact ih (n-(j+1)) (by omega) rest (more good) at_.advance lt rfl

def Script (H : History k d) (t : Thread k) (cs : List Call) : Prop :=
  ∀ u : Thread k, u.1 = t.1 → wp u = wp t →
    H.Guide u 0 0 0 cs (Tree.program u (tasks k H.runs u.1))

theorem Script.offers (script : H.Script t cs) (n : Nat) :
    H.PastOffers t n (agrees cs[n]?) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u i r o ins hr hx past
    obtain ⟨_,eq⟩ := H.count hr hx
    obtain ⟨hc,hw,_,hm⟩ := Loc.meet.inj eq
    have g := script u (Fin.ext hc.symm) hw.symm
    rw [hm]
    apply Guide.give (cs := cs) (m := 0) (p := 0) g (H.program u) (by simp)
      (Nat.zero_le _) hr (by rw [hc,hw,hm] at hx; exact hx) past
    intro j lt
    have off := @ih j (by omega)
    intro v i r o ins hv hq
    exact off hv (by rw [hc,hw]; exact hq)

end Lachesis.SparseAttention.History
#print axioms Lachesis.SparseAttention.History.Script.offers
