import Kernels.SpeculativeTree.FinePhaseWithin
import Kernels.SpeculativeTree.ChunkStallGate

/-! # Alignment of the final grid

Induct on the number of preceding CTA barriers. All writers and
arrivals in earlier phases are then known. The warp argument advances
all lanes to the last covered record of this phase. A partly observed
read at a stall need not be covered, but a store, barrier or exit
always lies inside the prefix. -/

namespace Lachesis.SpeculativeTree.Fine.Plans
open Front
variable {S : Launches} {n : Nat} {calls : Nat → Batch}
  {H : History S programs n calls} {t : S.Thread} {e : H.E} {i k : Nat} {y : Ev Location}
  (P : Plans H) (G : Transfers H) (h : H.Ready)

include G h

private theorem complete (ht : t.1.val%3 = 2)
    (previous : Before P t (H.barIndex t (P.atThread t ht).lane.cut))
    (seen : Chunk.Covered H t (P.atThread t ht).lane.cut)
    (short : (P.atThread t ht).lane.cut < (H.runs t).length) : False := by
  let Q := P.atThread t ht
  let f := countBars (calls (t.1.val/3)) t.2.1.val (t.2.2.val/32)
  refine P.observed ht (fun {u} hu => (P.atThread u hu).regular hu) h
    (fun m => f m ≤ H.barIndex t Q.lane.cut)
    (fun _ _ le cap => (count_mono _ _ _ le).trans cap) ?_
    (Q.phase le_rfl).ge seen short
  intro u hu hk hb hw _ cap observed less
  refine P.checked G hu ?_ observed less
  have eq := (P.atThread u hu).phase le_rfl
  have same (m : Nat) : countBars (calls (u.1.val/3)) u.2.1.val (u.2.2.val/32) m = f m :=
    congrFun (congr (congr (congrArg (fun k : Nat => countBars (calls (k/3)))
      (congrArg Fin.val hk)) hb) hw) m
  have high := (eq.trans (same _)).le.trans cap
  intro z hz gz a j l b he prev
  exact previous hz (gz.trans hk) he (prev.trans_le high)

private theorem through (m : Nat) : ∀ t : S.Thread, Before P t m := by
  induction m with
  | zero =>
    intro t u hu hk a i k y he lt
    exact (Nat.not_lt_zero _ lt).elim
  | succ m ih =>
    intro t u hu hk a i k y he lt relevant
    let Q := P.atThread u hu
    apply Q.within hu _ he
    · rcases relevant with bar|⟨b,rfl,wr,loc⟩
      · exact .inl bar
      exact .inr (.inr ⟨_,rfl,wr,.inl loc⟩)
    by_contra! out
    obtain ⟨j,_,eq,hit⟩ := H.own he
    obtain rfl : j = i := (Prod.mk.inj eq.symm).2
    obtain ⟨_,hi,_⟩ := Option.bind_eq_some_iff.mp hit
    have covered : Chunk.Covered H u Q.lane.cut := fun _ _ _ h => H.earlier he (.inl out) h
    apply P.complete G h hu _ covered (out.trans (List.getElem?_eq_some_iff.mp hi).1)
    have early := (H.barIndex_mono u out.le).trans (Nat.le_of_lt_succ lt)
    intro z hz gz e j l b ev before
    exact ih u hz gz ev (before.trans_le early)

theorem before (ht : t.1.val%3 = 2) (he : H.X.ev e = .own t (t,i) k y) :
    i ≤ (P.atThread t ht).lane.cut := by
  let Q := P.atThread t ht
  by_contra! out
  obtain ⟨m,_,eq,hx⟩ := H.own he
  obtain rfl : m = i := (Prod.mk.inj eq.symm).2
  obtain ⟨_,hi,_⟩ := Option.bind_eq_some_iff.mp hx
  have seen : Chunk.Covered H t Q.lane.cut := fun _ _ _ h => H.earlier he (.inl out) h
  exact P.complete G h ht (P.through G h _ _) seen (out.trans (List.getElem?_eq_some_iff.mp hi).1)

theorem aligned : P.Aligned := by
  intro t ht e i k y he
  exact (P.atThread t ht).within ht (P.before G h ht he) he

theorem full (ht : t.1.val%3 = 2) (present : H.Present t) :
    (P.atThread t ht).lane.cut = (H.runs t).length :=
  (P.atThread t ht).lane.le.eq_or_lt.resolve_right
    (P.complete G h ht (P.through G h _ _) (fun _ _ _ hit => present hit))

end Lachesis.SpeculativeTree.Fine.Plans
#print axioms Lachesis.SpeculativeTree.Fine.Plans.before
#print axioms Lachesis.SpeculativeTree.Fine.Plans.aligned
#print axioms Lachesis.SpeculativeTree.Fine.Plans.full
