import Kernels.DeepSeekRouter.Producer.Actual

namespace Lachesis.Router.Producer.Trace
open Front Flow

variable {g : Gate} {S : Launches} {k : KLaunch} {t : S.Thread}

private theorem next_le (r : Pair) (j : Nat) : nextMember r j ≤ j + 12 := by
  unfold nextMember; split <;> omega

theorem length_le (d : Trace g k t) : d.length ≤ 2^26 := by
  have h : start g k t ≤ 200 := by
    unfold start barrierAt barAt electionAt firstAt tanhAt afterClear
    cases g <;> simp only [extra] <;> split_ifs <;> omega
  unfold length endAt
  split
  · rename_i h0
    let r := (d.detail h0).groups
    let j := start g k t
    have ha : gatherAt t j ≤ 262 := by unfold gatherAt groupsAt j; split <;> omega
    have hb : getB r (gatherAt t j) ≤ 276 := by
      have := next_le r.a (getA (gatherAt t j)); unfold getB getA at *; omega
    have hc : getC r (gatherAt t j) ≤ 289 := by
      have := next_le r.b (getB r (gatherAt t j)); unfold getC; omega
    have hd : getD r (gatherAt t j) ≤ 302 := by
      have := next_le r.c (getC r (gatherAt t j)); unfold getD; omega
    have hs : sortAt r (gatherAt t j) ≤ 314 := by
      have := next_le r.d (getD r (gatherAt t j)); unfold sortAt; omega
    change flagsAt r j + 10 + 5 ≤ _
    unfold flagsAt nullableAt weightsAt weightAt packAt butterflyAt sumAt sigAt probeAt
      probeStart highAt lowAt
    split_ifs <;> omega
  · omega

private theorem next_ge (r : Pair) (j : Nat) : j < nextMember r j := by
  unfold nextMember; split <;> omega

theorem barrier_le (d : Groups t) (j : Nat) : j ≤ lowAt d j := by
  let i := gatherAt t j
  have ha : j ≤ getA i := by unfold getA i gatherAt groupsAt; split <;> omega
  have hb : j ≤ getB d i := by have := next_ge d.a (getA i); unfold getB; omega
  have hc : j ≤ getC d i := by have := next_ge d.b (getB d i); unfold getC; omega
  have hd : j ≤ getD d i := by have := next_ge d.c (getC d i); unfold getD; omega
  have hs : j ≤ sortAt d i := by have := next_ge d.d (getD d i); unfold sortAt; omega
  exact Nat.le_trans hs (Nat.le_add_right _ _)

theorem after_barrier (d : Trace g k t) (h : group t = 0) (hl : lane t < 8) :
    let z := (d.detail h).groups
    let j := start g k t
    d.meetAt 6 < probeReadAt z j ∧ probeReadAt z j < sigAt z j + 6 ∧
      sigAt z j + 6 < packAt z j + 12 ∧ packAt z j + 13 < weightsAt z j + 16 ∧
      weightsAt z j + 16 < d.endAt := by
  intro z j
  have h₁ : d.meetAt 6 < j := by rw [d.meetAt_bar]; unfold j start; omega
  have h₂ := barrier_le z j
  rw [endAt,dite_eq_left h]
  change _ ∧ _ ∧ _ ∧ _ ∧ _ < flagsAt z j + 10
  unfold flagsAt nullableAt weightsAt weightAt packAt butterflyAt sumAt sigAt probeReadAt
    probeAt probeStart highAt
  simp only [ite_eq_left hl]
  omega

theorem end_after_barrier (d : Trace g k t) : d.meetAt 6 < d.endAt := by
  rw [d.meetAt_bar,endAt]
  split
  next h =>
    have hb := barrier_le (d.detail h).groups (start g k t)
    have h₁ : barrierAt g k t < start g k t := by unfold start; omega
    unfold flagsAt nullableAt weightsAt weightAt packAt butterflyAt sumAt sigAt probeAt
      probeStart highAt
    split_ifs <;> omega
  unfold start; omega

end Lachesis.Router.Producer.Trace
