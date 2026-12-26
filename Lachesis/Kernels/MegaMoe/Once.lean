import Kernels.MegaMoe.Count

/-!
# Once between two visits

A thread that has been at one of the lines `F` is at one of them again only after a visit to line `K`. -/

namespace Lachesis.MegaMoe
open Front Flow Warp

/-- The lines `S` hold all that follow one of `F` before line `K`, and none of `F` is among them. -/
def onceOk (K : Nat) (F : List Nat) (S : List (Nat × Nat)) : Bool :=
  (F.all fun p => !Nat.beq p K && !within S p && Nat.blt p len && (Warp.succs p (line p).1 (line p).2).all (within S)) &&
  S.all fun (a, b) => (List.range (b - a)).all fun j => Nat.beq (a + j) K || (Warp.succs (a + j) (line (a + j)).1 (line (a + j)).2).all (within S)

variable {e : Env Nat Loc} {rs : List Rec} {z : State} {st : Nat → State} {ρ : Nat → Valuation}
namespace Way
variable (T : Way e rs z st ρ) {i j : Nat}
include T

theorem goes_len (hi : i < rs.length) (h : (st i).pc = len) : False := absurd (T.pc_lt hi) (by omega)

/-- **From the lines `F` back to them only by line `K`.** -/
theorem once {K : Nat} {F : List Nat} {S : List (Nat × Nat)} (ok : onceOk K F S = true) (hij : i < j) (hj : j < rs.length) (hp : (st i).pc ∈ F) (hq : (st j).pc ∈ F) : cnt st K i < cnt st K j := by
  unfold onceOk at ok
  rw [Bool.and_eq_true] at ok
  have hF : ∀ p ∈ F, p ≠ K ∧ within S p = false ∧ ∀ q ∈ Warp.succs p (line p).1 (line p).2, within S q = true := fun p h => by
    have := List.all_eq_true.1 ok.1 p h
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_dec, decide_eq_false_iff_not] at this
    exact ⟨this.1.1.1, this.1.1.2, List.all_eq_true.1 this.2⟩
  have hS : ∀ p, within S p = true → p ≠ K → ∀ q ∈ Warp.succs p (line p).1 (line p).2, within S q = true := fun p h hne => by
    obtain ⟨⟨a, b⟩, h1, h2⟩ := List.any_eq_true.1 h
    simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h2
    have := List.all_eq_true.1 (List.all_eq_true.1 ok.2 _ h1) (p - a) (List.mem_range.2 (by omega))
    rw [show a + (p - a) = p by omega, Bool.or_eq_true, beq_dec, decide_eq_true_eq] at this
    exact List.all_eq_true.1 (this.resolve_left hne)
  have key : ∀ n, i + 1 + n ≤ j → within S (st (i + 1 + n)).pc = true ∨ cnt st K i < cnt st K (i + 1 + n) := by
    intro n
    induction n with
    | zero =>
      intro hn
      rcases T.goes (i := i) (by omega) with h | ⟨h, -⟩
      · exact (T.goes_len (i := i + 1) (by omega) h).elim
      · exact .inl ((hF _ hp).2.2 _ h)
    | succ n ih =>
      intro hn
      rcases ih (by omega) with h | h
      · by_cases hK : (st (i + 1 + n)).pc = K
        · right
          have h1 := T.cnt_mono (K := K) (show i ≤ i + 1 + n by omega)
          change _ < cnt st K (i + 1 + n + 1)
          simp only [cnt]; rw [ite_eq_left hK]; omega
        · rcases T.goes (i := i + 1 + n) (by omega) with h2 | ⟨h2, -⟩
          · exact (T.goes_len (i := i + 1 + n + 1) (by omega) h2).elim
          · exact .inl (hS _ h hK _ h2)
      · exact .inr (h.trans_le (T.cnt_mono (by omega)))
  have h1 := key (j - (i + 1)) (by omega)
  rw [show i + 1 + (j - (i + 1)) = j by omega] at h1
  exact h1.resolve_left fun h => by rw [(hF _ hq).2.1] at h; cases h

theorem once_eq {K : Nat} {F : List Nat} {S : List (Nat × Nat)} (ok : onceOk K F S = true) (hi : i < rs.length) (hj : j < rs.length) (hp : (st i).pc ∈ F) (hq : (st j).pc ∈ F) (h : cnt st K i = cnt st K j) : i = j := by
  rcases Nat.lt_trichotomy i j with h1 | h1 | h1
  · have := T.once ok h1 hj hp hq; omega
  · exact h1
  · have := T.once ok h1 hi hq hp; omega

/-- Of two visits to a line with as many visits before is one. -/
theorem visit_eq {K : Nat} (hp : (st i).pc = K) (hq : (st j).pc = K) (h : cnt st K i = cnt st K j) : i = j := by
  have key : ∀ {i j}, i < j → (st i).pc = K → cnt st K i < cnt st K j := fun {i j} h1 h2 => by
    have := T.cnt_mono (K := K) (show i + 1 ≤ j by omega)
    simp only [cnt] at this; rw [ite_eq_left h2] at this; omega
  rcases Nat.lt_trichotomy i j with h1 | h1 | h1
  · have := key h1 hp; omega
  · exact h1
  · have := key h1 hq; omega
end Way
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.Way.once_eq
