import Kernels.MegaMoe.OwnShutT
import Kernels.MegaMoe.OwnLastT

/-! # Which lines use the first 65,536 bytes of a block's array: tables -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

theorem lowL1 : ((List.range 100).all fun j => shutL (clearB 0 65536) lastUse (5431 + j)) = true := by decide +kernel
theorem lowL2 : ((List.range 200).all fun j => shutL (clearB 0 65536) lastUse (5531 + j)) = true := by decide +kernel
theorem lowL3 : ((List.range 199).all fun j => shutL (clearB 0 65536) lastUse (5731 + j)) = true := by decide +kernel
theorem x5430 : ∀ q < len, potOk (tab [(0, 5431, 0), (5431, 5873, 1), (5873, 5923, 0), (5924, 5929, 0)]) [(5430, 1)] q = true := tab_ok (by decide +kernel)
/-- The loads: sixteen bytes a lane. -/
theorem lastLd_ok : (lastLd.all fun x => match line x.1 with
    | (none, .ld .weak (.sp .shared) 4 ds a) => Nat.beq ds.length 4 && isAt x.1 a [162016] (fun w r l σ => sa r (lastAt w (σ 162016) + 16 * l + x.2))
    | _ => false) = true := by decide +kernel
theorem lastLd_line {p δ : Nat} (hx : (p, δ) ∈ lastLd) : ∃ ds a, line p = (none, .ld .weak (.sp .shared) 4 ds a) ∧ ds.length = 4 ∧ isAt p a [162016] (fun w r l σ => sa r (lastAt w (σ 162016) + 16 * l + δ)) = true := by
  have h := List.all_eq_true.1 lastLd_ok _ hx
  split at h
  · rename_i hl
    rw [Bool.and_eq_true, Nat.beq_eq] at h
    exact ⟨_, _, hl, h.1, h.2⟩
  · cases h
theorem lastUse_is : ∀ p ∈ lastUse, p = 5507 ∨ p = 5613 ∨ ∃ δ ≤ 3584, (p, δ) ∈ lastLd := by
  intro p hp
  simp only [lastUse, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | h
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · right; right
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨512, by decide, by decide⟩
    · exact ⟨1024, by decide, by decide⟩
    · exact ⟨1536, by decide, by decide⟩
    · exact ⟨2048, by decide, by decide⟩
    · exact ⟨2560, by decide, by decide⟩
    · exact ⟨3072, by decide, by decide⟩
    · exact ⟨3584, by decide, by decide⟩
theorem lowL : ∀ p < len, p ∈ List.range 5431 ++ lastUse ∨ ∃ Z : Nat → Nat → Bool, (∀ n v, Z n v = true → clearB 0 65536 n v = true) ∧ shutL Z [] p = true := fun p hp => by
  by_cases h : p < 5431
  · exact .inl (List.mem_append_left _ (List.mem_range.2 h))
  have key : shutL (clearB 0 65536) lastUse p = true := by
    have get : ∀ {a n : Nat}, ((List.range n).all fun j => shutL (clearB 0 65536) lastUse (a + j)) = true → a ≤ p → p < a + n → shutL (clearB 0 65536) lastUse p = true := fun {a n} h h1 h2 => by
      have := List.all_eq_true.1 h (p - a) (List.mem_range.2 (by omega))
      rwa [show a + (p - a) = p by omega] at this
    have hp : p < 5930 := hp
    by_cases h1 : p < 5531
    · exact get lowL1 (by omega) (by omega)
    by_cases h2 : p < 5731
    · exact get lowL2 (by omega) (by omega)
    · exact get lowL3 (by omega) (by omega)
  unfold shutL at key
  by_cases h1 : p ∈ lastUse
  · exact .inl (List.mem_append_right _ h1)
  refine .inr ⟨_, fun _ _ h => h, ?_⟩
  have h2 : lastUse.any (Nat.beq p) = false := by
    rw [Bool.eq_false_iff]; intro h; obtain ⟨x, h3, h4⟩ := List.any_eq_true.1 h; rw [Nat.beq_eq] at h4; exact h1 (h4 ▸ h3)
  rw [h2] at key
  unfold shutL; exact key
end Lachesis.MegaMoe
