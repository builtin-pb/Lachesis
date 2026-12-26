import Kernels.MegaMoe.ToldY

/-! # The counts' lines, looked up -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

def lowR (p : Nat) : Bool := (taps (line p).2).all fun x => !x.wr || farR p x.src x.n
theorem low_rest : ((List.range len).all fun p => (([153, 273, 293, 326, 2983, 4623, 4950, 5340] : List Nat) ++ (farLs ++ scaLs)).any (Nat.beq p) || (taps (line p).2).all (fun x => !x.wr) || lowR p) = true := by decide +kernel
theorem low_taps {p : Nat} (hp : p < len) : p ∈ ([153, 273, 293, 326, 2983, 4623, 4950, 5340] : List Nat) ∨ lowOk p = true ∨ lowR p = true := by
  have h := List.all_eq_true.1 low_rest p (List.mem_range.2 hp)
  rw [Bool.or_eq_true, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · obtain ⟨q, h1, h2⟩ := List.any_eq_true.1 h
    rw [Nat.beq_eq] at h2; subst h2
    rcases List.mem_append.1 h1 with h | h
    · exact .inl h
    rcases List.mem_append.1 h with h | h
    · exact .inr (.inl (List.all_eq_true.1 far_ok _ h))
    · exact .inr (.inl (List.all_eq_true.1 sca_low _ h))
  · refine .inr (.inl (List.all_eq_true.2 fun x hx => ?_))
    rw [List.all_eq_true.1 h x hx, Bool.true_or]
  · exact .inr (.inr h)
/-- They go to the thread's own block. -/
theorem late_own : ([5507, 5613].all fun p => match line p with
  | (_, .cpBulk .cluster (.sp .global) dst _ (.bytes _) _ _ _) => (rd (bankAt p) dst).any fun t => tryAt p t fun _ r _ _ v => Nat.beq (v / 2 ^ 24) r && Nat.blt (v % 2 ^ 24) (2 ^ 23)
  | _ => false) = true := by decide +kernel
theorem late_there : domOk 5431 [(5432, 5873)] = true ∧ line 5431 = (none, .fence (.proxy (.sp .shared))) := by decide +kernel
end Lachesis.MegaMoe
