import Kernels.FA4SplitContext.SoftFeedSite

/-! # Decoding the two halves of the packed tile

The elected lane has the only upper post in each warp. All other
lanes proceed from the election directly to the next correction test. -/
namespace Lachesis.FA4SplitContext.Soft.Feed
open Front Flow Prepare Tile
open Dispatch (Location Record)
open Corr.Fix (Block)
variable {c : FA4SplitContext.Call} {S : Launches} {p f : Launched}
  {t : S.Thread} {B : Block c} {D : Transcript} {x : Entry Location}
  {j i k m pc o n b : Nat} {r : Record}

private theorem store_site
    (h : (stores f t D j pc ++ [readFlag t b 208 n])[i]? = some x)
    (shape : x.shape m r) (hit : Contact r k o) :
    k=0 ∧ ((i=4 ∧ o=flag t.2.2.val 112) ∨
      (i=10 ∧ o=flag t.2.2.val 128 ∧ lead f t=(S.prog.env t).lane)) := by
  rcases lt_or_ge i (stores f t D j pc).length with lt|ge
  · rw [List.getElem?_append_left lt] at h
    rcases lt_or_ge i 10 with small|large
    · interval_cases i <;> cases Option.some.inj h
      · exact (Clear.tcDone shape hit).elim
      · exact (Clear.placed shape hit).elim
      · exact (Clear.tcDone shape hit).elim
      · exact (Clear.fence shape hit).elim
      · have q := release_site shape hit
        exact ⟨q.1,.inl ⟨rfl,q.2.1.symm⟩⟩
      · exact (Clear.placed shape hit).elim
      · exact (Clear.tcDone shape hit).elim
      · exact (Clear.fence shape hit).elim
      · exact (Clear.warp shape hit).elim
      exact (Clear.meeting shape hit).elim
    by_cases won : lead f t=(S.prog.env t).lane
    · have eq : i=10 := by
        have : i<11 := by simp only [stores,give,won,↓reduceIte] at lt; exact lt
        omega
      subst i
      simp only [stores,give,won,↓reduceIte,List.getElem?_cons_succ,
        List.getElem?_cons_zero,Option.some.injEq] at h
      subst x
      have q := release_site shape hit
      exact ⟨q.1,.inr ⟨rfl,q.2.1.symm,won⟩⟩
    have : i<10 := by simp only [stores,give,won,↓reduceIte] at lt; exact lt
    omega
  rw [List.getElem?_append_right ge] at h
  have eq := List.mem_singleton.mp (List.mem_of_getElem? h)
  subst x
  exact (Clear.flag208 shape hit).elim

private theorem turn_site (h : (turn f t D j)[i]? = some x)
    (shape : x.shape m r) (hit : Contact r k o) :
    (k=1 ∧ i=(if j=0 then 1 else 0) ∧ o=flag t.2.2.val 96) ∨
    k=0 ∧ ((i=11 ∧ o=flag t.2.2.val 112) ∨
      (i=17 ∧ o=flag t.2.2.val 128 ∧ lead f t=(S.prog.env t).lane)) := by
  rcases lt_or_ge i 7 with lt|ge
  · cases j with
    | zero =>
      interval_cases i <;> cases Option.some.inj h
      · exact (Clear.flag208 shape hit).elim
      · have q := query_site shape hit
        exact .inl ⟨q.1,rfl,q.2.symm⟩
      · exact (Clear.fence shape hit).elim
      · exact (Clear.source shape hit).elim
      · exact (Clear.source shape hit).elim
      · exact (Clear.fence shape hit).elim
      exact (Clear.named shape hit).elim
    | succ j =>
      interval_cases i <;> cases Option.some.inj h
      · have q := query_site shape hit
        exact .inl ⟨q.1,rfl,q.2.symm⟩
      · exact (Clear.fence shape hit).elim
      · exact (Clear.source shape hit).elim
      · exact (Clear.source shape hit).elim
      · exact (Clear.store shape hit).elim
      · exact (Clear.fence shape hit).elim
      exact (Clear.named shape hit).elim
  have q : ((turn f t D j).drop 7)[i-7]? = some x := by
    rw [List.getElem?_drop,Nat.add_sub_of_le ge]
    exact h
  right
  cases j <;> simp only [turn,openBlock,moreBlock,ready,again,List.cons_append,List.nil_append,
    List.drop_succ_cons,List.drop_zero] at q <;>
    obtain ⟨same,⟨z,e⟩|⟨z,e,won⟩⟩ := store_site q shape hit <;>
    first | exact ⟨same,.inl ⟨by omega,e⟩⟩ | exact ⟨same,.inr ⟨by omega,e,won⟩⟩

theorem position (pos : 0 < size B)
    (h : (trace p f t B D)[i]?=some x) (shape : x.shape m r) (hit : Contact r k o) :
    ∃ j < size B,
      (k=1 ∧ i=scoreAt p f t B j ∧ o=flag t.2.2.val 96) ∨
      k=0 ∧ ((i=atBlock p f t B j+11 ∧ o=flag t.2.2.val 112) ∨
        (i=atBlock p f t B j+17 ∧ o=flag t.2.2.val 128 ∧ lead f t=(S.prog.env t).lane)) := by
  rcases trace_part pos h with q|⟨j,hj,d,rfl,q⟩|⟨_,_,q⟩|⟨_,_,q⟩
  · exact (prior_clear x q shape hit).elim
  · refine ⟨j,hj,?_⟩
    rcases turn_site q shape hit with ⟨a,rfl,e⟩|⟨a,⟨rfl,e⟩|⟨rfl,e,won⟩⟩
    · exact .inl ⟨a,rfl,e⟩
    · exact .inr ⟨a,.inl ⟨rfl,e⟩⟩
    exact .inr ⟨a,.inr ⟨rfl,e,won⟩⟩
  · exact (report_clear x (List.mem_of_getElem? q) shape hit).elim
  exact (pickup_clear x (List.mem_of_getElem? q) shape hit).elim

end Lachesis.FA4SplitContext.Soft.Feed
#print axioms Lachesis.FA4SplitContext.Soft.Feed.position
