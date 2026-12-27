import Kernels.MoeDispatch.Results

/-! # Each bit of a ballot and the first lane it names

The fold sets independent bits, one per offer. Reversing the bits
and taking the leading-bit shift selects the least lane in the mask. -/

namespace Lachesis.Dispatch

private theorem ofBits_spec (p : Nat → Bool) : ∀ n, ofBits n p < 2 ^ n ∧ ∀ i, (ofBits n p).testBit i = (decide (i < n) && p i)
  | 0 => ⟨by simp [ofBits], fun i => by simp [ofBits]⟩
  | n + 1 => by
    obtain ⟨h1, h2⟩ := ofBits_spec p n
    have succ : ofBits (n+1) p = ofBits n p + if p n then 2 ^ n else 0 := by
      unfold ofBits
      rw [List.range_succ, List.foldl_append]
      by_cases h : p n <;> simp [h]
    rw [succ]
    by_cases h : p n
    · rw [ite_eq_left h]
      refine ⟨by rw [Nat.pow_succ]; omega, fun i => ?_⟩
      rw [Nat.add_comm]
      by_cases hi : i = n
      · subst hi; rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow h1]; simp [h]
      · rcases Nat.lt_or_gt_of_ne hi with h3 | h3
        · rw [Nat.testBit_two_pow_add_gt h3, h2]; simp [h3, show i < n + 1 by omega]
        · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 2 ^ n + ofBits n p < 2 ^ (n + 1) by rw [Nat.pow_succ]; omega) (Nat.pow_le_pow_right (by decide) h3))]
          simp [show ¬i < n + 1 by omega]
    · rw [ite_eq_right h, Nat.add_zero]
      refine ⟨h1.trans (Nat.pow_lt_pow_right (by decide) (by omega)), fun i => ?_⟩
      rw [h2]
      by_cases hi : i = n
      · subst hi; simp [h]
      · congr 1; simp; omega

theorem ballot_bits (ins : Offers) :
    voteOf .ballot ins < 2^32 ∧ ∀ i : Fin 32,
      (voteOf .ballot ins).testBit i = (ins i).any (·.arg != 0) := by
  let f (i : Nat) := (ins ⟨i%32,by omega⟩).any (·.arg != 0)
  have eq : voteOf .ballot ins = ofBits 32 f := by
    unfold voteOf ofBits
    rw [← List.map_coe_finRange_eq_range,List.foldl_map,List.foldl_filter]
    simp only [f,Nat.mod_eq_of_lt (Fin.isLt _)]
  rw [eq]
  have hf := ofBits_spec f 32
  exact ⟨hf.1,fun i => by rw [hf.2]; simp [f,i.isLt,Nat.mod_eq_of_lt i.isLt]⟩

private theorem msb_spec (x : Nat) : ∀ w, match msb? w x with | some i => i < w ∧ x.testBit i = true ∧ ∀ j < w, x.testBit j = true → j ≤ i | none => ∀ j < w, x.testBit j = false
  | 0 => by intro j hj; omega
  | w + 1 => by
    have e : msb? (w + 1) x = if x.testBit w then some w else msb? w x := by
      unfold msb?; rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append, List.find?_cons]; cases x.testBit w <;> rfl
    have ih := msb_spec x w
    rw [e]
    by_cases h : x.testBit w = true
    · rw [ite_eq_left h]; exact ⟨by omega, h, fun j hj _ => by omega⟩
    · rw [ite_eq_right h]
      have h : x.testBit w = false := by simpa using h
      split at ih
      · exact ⟨by omega, ih.2.1, fun j hj hb => (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj)).elim (fun h' => ih.2.2 j h' hb) fun e => by rw [e, h] at hb; cases hb⟩
      · exact fun j hj => (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj)).elim (ih j) fun e => e ▸ h

private theorem brev_bit {x i : Nat} (hi : i < 32) : (AluOp.apply (.brev 32) [x]).testBit i = x.testBit (31 - i) := by
  change (ofBits 32 (fun j => x.testBit (31-j))).testBit i = _
  rw [(ofBits_spec _ _).2, decide_eq_true hi, Bool.true_and]

def leader (x : Nat) : Nat :=
  AluOp.apply (.bfind 32 false true) [AluOp.apply (.brev 32) [x]]

theorem leader_iff {x i : Nat} (hi : i < 32) (yes : x.testBit i = true) :
    leader x = i ↔ ∀ k < i, x.testBit k = false := by
  let y := AluOp.apply (.brev 32) [x]
  have sees : y.testBit (31-i) = true := by
    rw [brev_bit (by omega),show 31-(31-i) = i by omega,yes]
  have spec := msb_spec y 32
  cases h : msb? 32 y with
  | none =>
    rw [h] at spec
    rw [spec _ (by omega)] at sees
    contradiction
  | some j =>
    rw [h] at spec
    obtain ⟨hj,hit,max⟩ := spec
    have le := max _ (by omega) sees
    have eq : leader x = 31 - j := by
      change (match msb? 32 y with | some k => 32-1-k | none => 2^32-1) = _
      rw [h]
    rw [eq]
    constructor
    · intro he k hk
      by_contra hs
      have := max (31-k) (by omega) (by
        rw [brev_bit (by omega),show 31-(31-k) = k by omega]; simpa using hs)
      omega
    · intro no
      by_contra ne
      rw [brev_bit hj,no _ (by omega)] at hit
      contradiction

end Lachesis.Dispatch
#print axioms Lachesis.Dispatch.leader_iff
