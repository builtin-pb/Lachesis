import Kernels.TopkMask.LaneInterval

/-! # Every mark precedes every reset

Choose a reset with the fewest marks before it. Those marks form
an interval. Its own leader is among them, and the branch tests that
leader's returned ticket. The ticket requires at least as many marks
as all three leaders can issue. Thus the interval contains all marks.
-/

namespace Lachesis.TopkMask.History.Group
open Front Exec Classical
variable {S : Launches} {H : History S} {κ : Fin S.launches.length}
    {raw word : List (Option Nat × Loc)} {A : Finset H.E} {phase cta : H.E → Nat}
    {N : Nat} (P : H.Group κ raw word A phase cta N)

include P

theorem after (v l) (store : Store H.X κ.val v l) (hl : l ∈ word) (nv : v ∉ A) :
    ∀ a ∈ A, H.X.co a v := by
  have possible : ∃ n, ∃ w l, Store H.X κ.val w l ∧ l ∈ word ∧ w ∉ A ∧
      (A.filter (H.X.co · w)).card = n := ⟨_,v,l,store,hl,nv,rfl⟩
  obtain ⟨w,k,sw,hk,nw,size⟩ := Nat.find_spec possible
  let B := A.filter (H.X.co · w)
  have sub : B ⊆ A := Finset.filter_subset _ _
  have late (u p) (su : Store H.X κ.val u p) (hp : p ∈ word) (nu : u ∉ B) :
      ∀ a ∈ B, H.X.co a u := by
    intro a ha
    obtain ⟨ha,caw⟩ := Finset.mem_filter.mp ha
    by_cases au : u ∈ A
    · have cw := (H.ok.wf.co_total w u sw.1 su.1 ⟨k,sw.2.1,(P.store au hk).2.1⟩
        (by rintro rfl; contradiction)).resolve_right fun cuw => nu (Finset.mem_filter.mpr ⟨au,cuw⟩)
      exact H.ok.wf.co_trans a w u caw cw ⟨p,(P.store ha hp).2.1,su.2.1⟩
    by_contra no
    have cua := (H.ok.wf.co_total a u (P.rmw ha).2.1 su.1
      ⟨p,(P.store ha hp).2.1,su.2.1⟩ (by rintro rfl; contradiction)).resolve_left no
    have smaller : (A.filter (H.X.co · u)).card < B.card := by
      apply Finset.card_lt_card
      refine ⟨?_,fun rev => no (Finset.mem_filter.mp (rev (Finset.mem_filter.mpr ⟨ha,caw⟩))).2⟩
      intro b hb
      obtain ⟨hb,cbu⟩ := Finset.mem_filter.mp hb
      have cba := H.ok.wf.co_trans b u a cbu cua ⟨p,(P.store hb hp).2.1,(P.store ha hp).2.1⟩
      exact Finset.mem_filter.mpr ⟨hb,H.ok.wf.co_trans b a w cba caw
        ⟨k,(P.store hb hk).2.1,sw.2.1⟩⟩
    have least : Nat.find possible ≤ (A.filter (H.X.co · u)).card := Nat.find_min' possible
      ⟨u,p,su,hp,au,rfl⟩
    exact smaller.not_ge (le_trans (le_of_eq size) least)
  obtain ⟨a,ha,cause,test⟩ := (P.reset w k sw hk nw).2
  have caw := H.ok.co_of_cause (P.rmw ha).2.1 sw.1 ⟨k,(P.store ha hk).2.1,sw.2.1⟩
    (by rintro rfl; contradiction) cause
  have inside : a ∈ B := Finset.mem_filter.mpr ⟨ha,caw⟩
  have C := P.interval sub late
  have value := test B sub C inside
  rw [C.reads H.ok inside] at value
  have ticket := Val.num.inj value
  have all : B = A := by
    have := MbWord.rank_lt_card inside H.ok
    have := P.card
    exact Finset.eq_of_subset_of_card_le sub (by omega)
  rw [all] at late
  exact late v l store hl nv

theorem counter : Counter H.X word A :=
  P.interval (fun _ h => h) P.after

end Lachesis.TopkMask.History.Group
#print axioms Lachesis.TopkMask.History.Group.counter
