import Kernels.TopkMask.RadixAtoms
import Kernels.TopkMask.RadixShared

/-! # Safety of the vote without correctness of the keys

A lane can visit at most 57 staged words. Even if every visit of
every lane in the three blocks targets the same bin, a sum of 256
such bins fits. Thus a completed scan is decreasing in the weak
sense, whatever the digits and the common rank happen to be. -/

namespace Lachesis.TopkMask.Radix

abbrev maxLocal : Nat := 1024 * 57
abbrev maxGlobal : Nat := 3 * maxLocal

namespace Phase

variable {I : Ids} {E : Type} {G : Exec I E} {fp : List I.Loc} {A : Finset E}
  {y : E → Nat} {r : E} {n : Nat}

private theorem read_le (P : Phase G fp A y r) (h : G.Admitted)
    (read : Loaded 4 (G.rv r) n) (f : E → Nat) {k limit : Nat}
    (bound : ∀ a ∈ A, f a < k) (one : ∀ a ∈ A, ∀ b ∈ A, f a = f b → a = b)
    (value : ∀ a ∈ A, y a ≤ limit) : n ≤ k * limit := by
  have card : A.card ≤ k := by
    rw [← Finset.card_range k]
    exact Finset.card_le_card_of_injOn f (fun a ha => Finset.mem_range.mpr (bound a ha))
      (fun a ha b hb eq => one a ha b hb eq)
  rw [P.read_sum h] at read
  change n = ((∑ a ∈ A, y a) % 2^32) % 2^32 at read
  rw [read,Nat.mod_mod]
  refine (Nat.mod_le _ _).trans ((Finset.sum_le_sum value).trans ?_)
  rw [Finset.sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ card

/-- A partial history need not contain every visit. Only the injection
of actual unit increments into lane and visit pairs is needed. -/
theorem local_le (P : Phase G fp A (fun _ => 1) r) (h : G.Admitted)
    (read : Loaded 4 (G.rv r) n) (lane visit : E → Nat)
    (bound : ∀ a ∈ A, lane a < 1024 ∧ visit a < 57)
    (one : ∀ a ∈ A, ∀ b ∈ A, lane a = lane b → visit a = visit b → a = b) :
    n ≤ maxLocal := by
  have card := P.read_le h read (fun a => 57 * lane a + visit a) (k := maxLocal) (limit := 1)
    (fun a ha => by have := bound a ha; unfold maxLocal; omega)
    (fun a ha b hb eq => by
      have := bound a ha
      have := bound b hb
      exact one a ha b hb (by omega) (by omega))
    (fun _ _ => le_rfl)
  simpa using card

theorem global_le (P : Phase G fp A y r) (h : G.Admitted)
    (read : Loaded 4 (G.rv r) n) (cta : E → Nat)
    (bound : ∀ a ∈ A, cta a < 3) (one : ∀ a ∈ A, ∀ b ∈ A, cta a = cta b → a = b)
    (value : ∀ a ∈ A, y a ≤ maxLocal) : n ≤ maxGlobal :=
  P.read_le h read cta bound one value

end Phase

namespace Scan

variable {s : Nat → Nat → Nat} {m u v : Nat}

private def padded (s : Nat → Nat → Nat) (a i : Nat) :=
  if i < 256 then s a i else 0

/-- For adjacent windows the outgoing left edge and incoming right edge
account for the entire difference. Zero extension treats the last
lane exactly like the others. -/
private theorem slide (step : Scan s) (start : ∀ i < 256, s 0 i ≤ maxGlobal) (a : Nat) (ha : a ≤ 8) :
    ∀ i, padded s a i ≤ 2^a * maxGlobal ∧
    padded s a i + padded s 0 (i+2^a) = padded s a (i+1) + padded s 0 i := by
  induction a with
  | zero =>
    intro i
    refine ⟨?_,Nat.add_comm ..⟩
    simp only [Nat.pow_zero,Nat.one_mul,padded]
    split
    · exact start _ (by assumption)
    · exact Nat.zero_le _
  | succ a ih =>
    have prev := ih (by omega)
    have size : 2^a ≤ 128 := Nat.pow_le_pow_right (by decide) (by omega : a ≤ 7)
    have pair (i : Nat) :
        padded s (a+1) i = padded s a (i+2^a) + padded s a i := by
      by_cases hi : i < 256
      · have lim : padded s a (i+2^a) + padded s a i < 2^32 := by
          have := (prev i).1
          have := (prev (i+2^a)).1
          unfold maxGlobal maxLocal at *
          omega
        simp only [padded,hi,↓reduceIte] at lim ⊢
        rw [step a ha i hi]
        by_cases near : i+2^a < 256
        · rw [ite_eq_left near] at lim
          rw [ite_eq_left near,ite_eq_left near]
          exact Nat.mod_eq_of_lt lim
        · simp [near]
      · simp [padded,hi,show ¬i+2^a < 256 from fun h => hi ((Nat.le_add_right _ _).trans_lt h)]
    intro i
    have l := prev i
    have r := prev (i+2^a)
    rw [pair,pair,Nat.pow_succ,show i + 2^a * 2 = i + 2^a + 2^a by omega,
      show i + 1 + 2^a = i + 2^a + 1 by omega]
    unfold maxGlobal maxLocal at *
    omega

private theorem ordered (step : Scan s) (start : ∀ i < 256, s 0 i ≤ maxGlobal) :
    Antitone (padded s 8) := by
  refine antitone_nat_of_succ_le fun i => ?_
  have eq := (slide step start 8 le_rfl i).2
  rw [show padded s 0 (i+2^8) = 0 from ite_eq_right (by omega)] at eq
  omega

/-- No assumption here that the rank is in range or that any winner
exists. The last comparison of one lane rules out all larger lanes. -/
theorem exclusive (step : Scan s) (start : ∀ i < 256, s 0 i ≤ maxGlobal)
    (hm : m < 2^32) (left : store s m u) (right' : store s m v) : u = v := by
  have lt (i : Nat) (hi : i < 256) : s 8 i < 2^32 := by
    have e := (slide step start 8 le_rfl i).1
    rw [padded,ite_eq_left hi] at e
    exact e.trans_lt (by decide)
  have rules (a b : Nat) (ha : store s m a) (hb : store s m b) : ¬a < b := by
    intro ab
    have la := ha.1
    have lb := hb.1
    have cmp := ordered step start (show a+1 ≤ b from ab)
    rw [padded,ite_eq_left lb,padded,ite_eq_left (by omega)] at cmp
    have test := ha.2
    rw [right,ite_eq_right (by omega)] at test
    have hi := ((fired_iff (lt a la) (lt (a+1) (by omega)) hm).mp test).1
    have rb : right s b < 2^32 := by
      unfold right
      split
      · decide
      · exact lt _ (by omega)
    exact (Nat.not_le_of_gt hi) (((fired_iff (lt b lb) rb hm).mp hb.2).2.trans cmp)
  exact Nat.le_antisymm (Nat.le_of_not_gt (rules v u right' left))
    (Nat.le_of_not_gt (rules u v left right'))

end Scan
end Lachesis.TopkMask.Radix
#print axioms Lachesis.TopkMask.Radix.Phase.local_le
#print axioms Lachesis.TopkMask.Radix.Phase.global_le
#print axioms Lachesis.TopkMask.Radix.Scan.exclusive
