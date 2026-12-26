import Kernels.TopkMask.LaneMeetings

/-! # What remains in the counter while a leader waits

A missing exit increment prevents a reset. Without writes by later
launches, the last mark is then the coherence-last writer of each
byte. Its ticket plus one is the exact number of present increments.
-/

namespace Lachesis.TopkMask.History.Group
open Front Exec Classical
variable {S : Launches} {H : History S} {κ : Fin S.launches.length}
    {raw word : List (Option Nat × Loc)} {A : Finset H.E} {phase cta : H.E → Nat}
    {N c : Nat} (P : H.Group κ raw word A phase cta N)

include P

theorem incomplete (pos : 0 < N) (hc : c < 3)
    (missing : ∀ a ∈ A, cta a = c → phase a + 1 ≠ N) :
    A.card < 3*N := by
  by_contra! all
  obtain ⟨a,ha,_,eq,hc'⟩ := (P.meetings.marks H.ok).heard all
    (u := N-1) (by omega) hc
  exact missing a ha hc' (by omega)

theorem no_reset (lt : A.card < 3*N) {w : H.E} {l : Option Nat × Loc}
    (st : Store H.X κ.val w l) (hl : l ∈ word) : w ∈ A := by
  by_contra n
  obtain ⟨a,ha,_,test⟩ := (P.reset w l st hl n).2
  have ticket := test A (fun _ h => h) P.counter ha
  rw [P.counter.reads H.ok ha] at ticket
  have := Val.num.inj ticket
  have := MbWord.rank_lt_card ha H.ok
  omega

theorem last (latest : ∀ t : S.Thread, κ.val < t.1.val → ∀ e, H.X.thOf e ≠ some t)
    (pos : 0 < A.card) (lt : A.card < 3*N) :
    ∃ w ∈ A, H.X.wv w = .num A.card ∧
      ∀ l ∈ word, ∀ z, H.X.Writes z → H.X.In z l → z = w ∨ H.X.co z w := by
  obtain ⟨w,hw,rank⟩ := P.counter.all_tickets H.ok (A.card-1) (by omega)
  refine ⟨w,hw,?_,?_⟩
  · rw [P.counter.increment H.ok hw,rank,Nat.sub_add_cancel pos]
  intro l hl z wz lz
  by_cases cur : Store H.X κ.val z l
  · have hz := P.no_reset lt cur hl
    have bound := MbWord.rank_lt_card hz H.ok
    rcases (show H.X.rank A z ≤ H.X.rank A w from by omega).eq_or_lt with eq|less
    · exact .inl (P.counter.unique H.ok hz hw eq)
    · exact .inr ((P.counter.co_iff H.ok hz hw).mpr less)
  rcases P.outside_call wz hl lz cur with before|⟨t,gt,ht,_⟩
  · exact .inr (before w hw)
  exact (latest t gt z ht).elim

end Lachesis.TopkMask.History.Group
#print axioms Lachesis.TopkMask.History.Group.last
