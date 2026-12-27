import Kernels.MoeDispatch.Send.Schedule

/-! # Intersecting three matching rank bits with the valid lanes

Reason at one arbitrary bit of the ballot. A lane survives each pass
exactly when its offered digit agrees with the requested digit.
-/

namespace Lachesis.Dispatch.Send
open Front Lachesis.Flow

variable {s x y step q prior : Nat} {v : Told}

private theorem digit_kept (hs : s < 32)
    (vote : (v.ins ⟨s,hs⟩).any (·.arg != 0) = decide (digit y step ≠ 0)) :
    (keep q step prior v).testBit s = true ↔
      prior.testBit s = true ∧ (digit q step = 0 ↔ digit y step = 0) := by
  have bit : (mask v).testBit s = decide (digit y step ≠ 0) :=
    ((ballot_bits v.ins).2 ⟨s,hs⟩).trans vote
  rw [keep,Nat.testBit_and,Nat.testBit_xor,bit]
  have yes : invalid.testBit s = true := by rw [invalid,Nat.testBit_two_pow_sub_one,decide_eq_true hs]
  by_cases a : digit q step = 0 <;> by_cases b : digit y step = 0 <;>
    simp [a,b,yes]

private theorem digits :
    ∀ a < 8, ∀ b < 8, ((digit a 1 = 0 ↔ digit b 1 = 0) ∧
      (digit a 2 = 0 ↔ digit b 2 = 0) ∧ (digit a 4 = 0 ↔ digit b 4 = 0)) ↔ a = b := by
  decide

theorem Ballots.voted (v : Ballots) (hs : s < 32) (hq : q < 8)
    (args : ∀ m < 4, (v.atVote m).ins ⟨s,hs⟩ = some ⟨voteSite m,voteArg x m⟩) :
    (v.same q).testBit s = true ↔ active x ∧ rank x = q := by
  have alive : (mask v.alive).testBit s = true ↔ active x := by
    have seen : v.alive.ins ⟨s,hs⟩ = some ⟨voteSite 0,ind (active x)⟩ := args 0 (by decide)
    have bit : (mask v.alive).testBit s = (v.alive.ins ⟨s,hs⟩).any (·.arg != 0) :=
      (ballot_bits _).2 ⟨s,hs⟩
    rw [bit,seen]
    by_cases a : active x <;> simp [ind,a]
  have arg (m : Nat) (hm : m < 4) (pos : m ≠ 0) :
      ((v.atVote m).ins ⟨s,hs⟩).any (·.arg != 0) = decide (digit (rank x) (2^(m-1)) ≠ 0) := by
    rw [args m hm,voteArg,ite_eq_right pos,bitOffer]
    by_cases a : digit (rank x) (2^(m-1)) = 0 <;> simp [ind,a]
  have low : (v.low.ins ⟨s,hs⟩).any (·.arg != 0) = decide (digit (rank x) 1 ≠ 0) :=
    arg 1 (by decide) (by decide)
  have mid : (v.mid.ins ⟨s,hs⟩).any (·.arg != 0) = decide (digit (rank x) 2 ≠ 0) :=
    arg 2 (by decide) (by decide)
  have high : (v.high.ins ⟨s,hs⟩).any (·.arg != 0) = decide (digit (rank x) 4 ≠ 0) :=
    arg 3 (by decide) (by decide)
  rw [same,digit_kept hs high,digit_kept hs mid,digit_kept hs low,alive,and_assoc,and_assoc]
  by_cases a : active x
  · rw [digits q hq _ (rank_lt a),eq_comm (a := q)]
  simp [a]

end Lachesis.Dispatch.Send
#print axioms Lachesis.Dispatch.Send.Ballots.voted
