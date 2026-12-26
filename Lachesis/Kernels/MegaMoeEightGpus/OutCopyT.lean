import Kernels.MegaMoeEightGpus.LateT
import Kernels.MegaMoeEightGpus.Site

/-! # The operands of the last loop's copies, arrivals, wait and loads: tables -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

/-- The slot that a copy goes to, by the slot's variable at 5892 or the round's own at 6047. -/
def flip1 (s : Nat) : Nat := AluOp.apply (.xor 32) [s, 1]
theorem last_in : (∃ dst src n q, line 5892 = (none, .cpBulk .cluster (.sp .global) dst src (.bytes n) (some q) none false) ∧ isAt 5892 dst [164001] (fun w r _ σ => sa r (lastAt w (σ 164001))) = true ∧ isAt 5892 q [164001] (fun w r _ σ => sa r (lastMb w (σ 164001))) = true) ∧
    ∃ dst src n q, line 6047 = (none, .cpBulk .cluster (.sp .global) dst src (.bytes n) (some q) none false) ∧ isAt 6047 dst [165392] (fun w r _ σ => sa r (lastAt w (flip1 (σ 165392)))) = true ∧ isAt 6047 q [165392] (fun w r _ σ => sa r (lastMb w (flip1 (σ 165392)))) = true :=
  ⟨⟨_, _, _, _, rfl, by decide +kernel, by decide +kernel⟩, _, _, _, _, rfl, by decide +kernel, by decide +kernel⟩
theorem last_arrL : (∃ x a n tx, line 5893 = (none, .arrive (.strong (.relaxed, .release) .cta) (.sp .shared) x a n tx) ∧ isAt 5893 a [164001] (fun w r _ σ => sa r (lastMb w (σ 164001))) = true ∧ isAt 5893 n [] (fun _ _ _ _ => 1) = true ∧ isAt 5893 tx [] (fun _ _ _ _ => 7168) = true) ∧
    ∃ x a n tx, line 6048 = (none, .arrive (.strong (.relaxed, .release) .cta) (.sp .shared) x a n tx) ∧ isAt 6048 a [165392] (fun w r _ σ => sa r (lastMb w (flip1 (σ 165392)))) = true ∧ isAt 6048 n [] (fun _ _ _ _ => 1) = true ∧ isAt 6048 tx [] (fun _ _ _ _ => 7168) = true :=
  ⟨⟨_, _, _, _, rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩, _, _, _, _, rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem last_waitL : ∃ x a q body p0 pos hint, line 6060 = (none, .waitLoop .acquire .cta x a .parity q body p0 pos hint) ∧ isAt 6060 a [165392] (fun w r _ σ => sa r (lastMb w (σ 165392))) = true ∧ isAt 6060 q [165393] (fun _ _ _ σ => σ 165393) = true := ⟨_, _, _, _, _, _, _, rfl, by decide +kernel, by decide +kernel⟩
theorem last_loads : ∀ x ∈ lastLd, ∃ ds a, line x.1 = (none, .ld .weak (.sp .shared) 4 ds a) ∧ ds.length = 4 ∧ ds.Nodup ∧ isAt x.1 a [165392] (fun w r l σ => sa r (lastAt w (σ 165392) + 16 * l + x.2)) = true := by
  have h : (lastLd.all fun x => match line x.1 with
    | (none, .ld .weak (.sp .shared) 4 ds a) => Nat.beq ds.length 4 && decide ds.Nodup && isAt x.1 a [165392] (fun w r l σ => sa r (lastAt w (σ 165392) + 16 * l + x.2))
    | _ => false) = true := by decide +kernel
  intro x hx
  have h1 := List.all_eq_true.1 h x hx
  split at h1
  · rename_i ds a hl
    rw [Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq] at h1
    exact ⟨ds, a, hl, h1.1.1, h1.1.2, h1.2⟩
  · cases h1

end Lachesis.MegaMoeEightGpus
