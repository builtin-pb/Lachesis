import Kernels.TopkMask.Marks
import Kernels.TopkMask.Counter

/-! # What the three leaders publish

Number the meetings from zero. An increment in meeting m must
follow a poll for 3m, except at the first meeting. The order of
the leaders within a meeting is immaterial. -/

namespace Lachesis.TopkMask
open Exec Classical
variable {I : Ids} {E : Type} {G : Exec I E} {fp : List I.Loc} {A : Finset E}
  {phase cta : E → Nat} {a b r : E}

/-- A mark between the previous reset and the first reset of this
call. A later mark has seen an increment in the same interval, whose
value meets the preceding threshold. -/
structure Meetings (G : Exec I E) (fp : List I.Loc) (A : Finset E) (phase cta : E → Nat)
    : Prop extends Counter G fp A where
  three : ∀ a ∈ A, cta a < 3
  once : ∀ a ∈ A, ∀ b ∈ A, phase a = phase b → cta a = cta b → a = b
  past : ∀ a ∈ A, phase a ≠ 0 → ∃ b ∈ A, G.co b a ∧
    ∃ n, G.wv b = .num n ∧ 3 * phase a ≤ n

namespace Meetings
variable (M : Meetings G fp A phase cta) (h : G.Admitted)
include M h

theorem marks : Marks A (G.rank A) phase cta where
  three := M.three
  once := M.once
  lower a ha := by
    by_cases zero : phase a = 0
    · simp [zero]
    obtain ⟨b, hb, hba, n, hv, ht⟩ := M.past a ha zero
    rw [M.increment h hb] at hv
    cases hv
    exact ht.trans ((M.co_iff h hb ha).mp hba)
  tickets := M.all_tickets h
  bounded _ ha := MbWord.rank_lt_card ha h

/-- A poll reaching its threshold covers every leader's mark
of that meeting, even when its source is already in the next triple. -/
theorem covered (hb : b ∈ A) {n m : Nat} (hv : G.wv b = .num n)
    (hn : 3 * (m + 1) ≤ n) (c : Nat) (hc : c < 3) :
    ∃ a ∈ A, phase a = m ∧ cta a = c ∧ (a = b ∨ G.co a b) := by
  rw [M.increment h hb] at hv
  cases hv
  obtain ⟨a, ha, ht, hp, hcta⟩ := (M.marks h).heard
    (hn.trans (MbWord.rank_lt_card hb h)) (Nat.lt_succ_self _) hc
  have le : G.rank A a ≤ G.rank A b := by omega
  exact ⟨a, ha, hp, hcta, le.eq_or_lt.imp (M.unique h ha hb) (M.co_iff h ha hb).2⟩

theorem only_winner (ha : a ∈ A) (hb : b ∈ A) (eq : G.rv a = G.rv b) : a = b := by
  rw [M.reads h ha, M.reads h hb] at eq
  exact M.unique h ha hb (Val.num.inj eq)

end Meetings
end Lachesis.TopkMask
