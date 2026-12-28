import Kernels.TopK.S3
import Kernels.TopK.E9

/-! # What is left of the claim: long rows with more than 2,048 scores in the bin at the margin -/

namespace Lachesis.TopK
open Front
variable {k : KLaunch} {d : KDecoded}

/-- A launch has its plan, if every such row's steps from the third on go through. -/
theorem plan_of_full (h : Setup k d) {n N B : Nat}
    (full : ∀ F ≥ 16, ∀ (ρ : Nat) (hρ : ρ < rows k) (L : Nat), L = length k ρ → L = len k ρ → 16384 < L ∧ L ≤ 2 ^ 19 → ∀ [Behind], ∀ b0 < 1024, IsBin3 k d ρ L b0 → 2048 < tot k d ρ L b0 → ∀ (M : Mem) (Ts : Nat → Nat → Tree), Grp k d h hρ L M →
      (∀ R < 8, ∀ b < 1024, Holds4 M (blk h hρ R) (528 + 4 * b) (tot k d ρ L b)) → (∀ r < 8, ∀ q < 1024, Ts r q = ((T2123 (t := tb h hρ r q) F L (st L r) (ln L r) (sg L r)).next []).next []) → Row h hρ (N + 37) (B + 328) false (n + 3) M Ts) : ∀ F ≥ 16, Plan h (fun t => T0 (k := k) (t := t) F) (mem0 k d) (Given k) (Mine k) (Dl k) (Won k d) (n + 5) (N + 37) (B + 328) :=
  plan_of_rest h (n := n + 3) (N := N) (B := B + 38) fun F hF ρ hρ L hL hL3 hL2 _ M Ts hM hh hT => by
    obtain ⟨b0, hb0, hbin⟩ := bin3_exists (k := k) (d := d) (ρ := ρ) hL2.1
    by_cases htot : tot k d ρ L b0 ≤ 2048
    · exact row_scat h hρ (N := N + 1) (B := B) (n := n) (by omega) hL2 hL3 hb0 hbin htot hM hh hT
    · exact full F hF ρ hρ L hL hL3 hL2 b0 hb0 hbin (by omega) M Ts hM hh hT
end Lachesis.TopK
#print axioms Lachesis.TopK.plan_of_full
