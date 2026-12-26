import Kernels.MegaMoe.OwnShutA
import Kernels.MegaMoe.OwnShutB
import Kernels.MegaMoe.OwnShutC
import Kernels.MegaMoe.OwnShutD
import Kernels.MegaMoe.OwnShutE
import Kernels.MegaMoe.OwnShutF

/-! # The tables of the lines that use the rows' places and the barriers there -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

theorem clr {p : Nat} (hp : p < len) : shutL clear3 allUse p = true := by
  have get : ∀ {a n : Nat}, ((List.range n).all fun j => shutL clear3 allUse (a + j)) = true → a ≤ p → p < a + n → shutL clear3 allUse p = true := fun {a n} h h1 h2 => by
    have := List.all_eq_true.1 h (p - a) (List.mem_range.2 (by omega))
    rwa [show a + (p - a) = p by omega] at this
  have hp : p < 5930 := hp
  by_cases h0 : p < 1500
  · exact get clr0 (by omega) (by omega)
  by_cases h1 : p < 1625
  · exact get clr1 (by omega) (by omega)
  by_cases h2 : p < 1750
  · exact get clr2 (by omega) (by omega)
  by_cases h3 : p < 1875
  · exact get clr3 (by omega) (by omega)
  by_cases h4 : p < 2000
  · exact get clr4 (by omega) (by omega)
  by_cases h5 : p < 2125
  · exact get clr5 (by omega) (by omega)
  by_cases h6 : p < 2250
  · exact get clr6 (by omega) (by omega)
  by_cases h7 : p < 2375
  · exact get clr7 (by omega) (by omega)
  by_cases h8 : p < 2500
  · exact get clr8 (by omega) (by omega)
  by_cases h9 : p < 2625
  · exact get clr9 (by omega) (by omega)
  by_cases h10 : p < 2750
  · exact get clr10 (by omega) (by omega)
  by_cases h11 : p < 2875
  · exact get clr11 (by omega) (by omega)
  by_cases h12 : p < 3000
  · exact get clr12 (by omega) (by omega)
  by_cases h13 : p < 3125
  · exact get clr13 (by omega) (by omega)
  by_cases h14 : p < 3250
  · exact get clr14 (by omega) (by omega)
  by_cases h15 : p < 3375
  · exact get clr15 (by omega) (by omega)
  by_cases h16 : p < 3500
  · exact get clr16 (by omega) (by omega)
  by_cases h17 : p < 3625
  · exact get clr17 (by omega) (by omega)
  by_cases h18 : p < 3750
  · exact get clr18 (by omega) (by omega)
  by_cases h19 : p < 3875
  · exact get clr19 (by omega) (by omega)
  by_cases h20 : p < 4000
  · exact get clr20 (by omega) (by omega)
  by_cases h21 : p < 4125
  · exact get clr21 (by omega) (by omega)
  by_cases h22 : p < 4250
  · exact get clr22 (by omega) (by omega)
  by_cases h23 : p < 4375
  · exact get clr23 (by omega) (by omega)
  by_cases h24 : p < 4500
  · exact get clr24 (by omega) (by omega)
  by_cases h25 : p < 4625
  · exact get clr25 (by omega) (by omega)
  by_cases h26 : p < 4750
  · exact get clr26 (by omega) (by omega)
  by_cases h27 : p < 4875
  · exact get clr27 (by omega) (by omega)
  by_cases h28 : p < 5000
  · exact get clr28 (by omega) (by omega)
  by_cases h29 : p < 5125
  · exact get clr29 (by omega) (by omega)
  by_cases h30 : p < 5250
  · exact get clr30 (by omega) (by omega)
  by_cases h31 : p < 5375
  · exact get clr31 (by omega) (by omega)
  by_cases h32 : p < 5500
  · exact get clr32 (by omega) (by omega)
  by_cases h33 : p < 5625
  · exact get clr33 (by omega) (by omega)
  by_cases h34 : p < 5750
  · exact get clr34 (by omega) (by omega)
  by_cases h35 : p < 5875
  · exact get clr35 (by omega) (by omega)
  exact get clr36 (by omega) (by omega)

theorem fewL : (allUse.all fun p => shutL (clearB 1024 17408) (rowUse ++ lastUse) p && shutL (clearB 205632 205664) mbA p && shutL (clearB 205776 205904) mbB p) = true := by decide +kernel

theorem shutL_iff {Z : Nat → Nat → Bool} {Ls : List Nat} {p : Nat} : shutL Z Ls p = true ↔ p ∈ Ls ∨ shutL Z [] p = true := by
  have : Ls.any (Nat.beq p) = true ↔ p ∈ Ls := by
    rw [List.any_eq_true]
    exact ⟨fun ⟨q, h1, h2⟩ => by rw [Nat.beq_eq] at h2; exact h2 ▸ h1, fun h => ⟨p, h, by rw [Nat.beq_eq]⟩⟩
  unfold shutL
  simp only [Bool.or_eq_true, this, List.any_nil, Bool.false_eq_true, false_or, or_assoc]
theorem shut_of {lo hi : Nat} {Ls : List Nat} (hZ : ∀ n v, clear3 n v = true → clearB lo hi n v = true) (hf : ∀ p ∈ allUse, shutL (clearB lo hi) Ls p = true) : ∀ p < len, p ∈ Ls ∨ ∃ Z : Nat → Nat → Bool, (∀ n v, Z n v = true → clearB lo hi n v = true) ∧ shutL Z [] p = true := fun p hp => by
  rcases shutL_iff.1 (clr hp) with h | h
  · rcases shutL_iff.1 (hf p h) with h | h
    · exact .inl h
    · exact .inr ⟨_, fun _ _ h => h, h⟩
  · exact .inr ⟨_, hZ, h⟩
theorem fewL_at {p : Nat} (h : p ∈ allUse) : (shutL (clearB 1024 17408) (rowUse ++ lastUse) p = true ∧ shutL (clearB 205632 205664) mbA p = true) ∧ shutL (clearB 205776 205904) mbB p = true := by
  have := List.all_eq_true.1 fewL p h
  rwa [Bool.and_eq_true, Bool.and_eq_true] at this
theorem shutsR : ∀ p < len, p ∈ rowUse ++ lastUse ∨ ∃ Z : Nat → Nat → Bool, (∀ n v, Z n v = true → clearB 1024 17408 n v = true) ∧ shutL Z [] p = true := shut_of (fun _ _ h => (clear3_ok h).1) fun _ h => (fewL_at h).1.1
theorem shutsA : ∀ p < len, p ∈ mbA ∨ ∃ Z : Nat → Nat → Bool, (∀ n v, Z n v = true → clearB 205632 205664 n v = true) ∧ shutL Z [] p = true := shut_of (fun _ _ h => (clear3_ok h).2.1) fun _ h => (fewL_at h).1.2
theorem shutsB : ∀ p < len, p ∈ mbB ∨ ∃ Z : Nat → Nat → Bool, (∀ n v, Z n v = true → clearB 205776 205904 n v = true) ∧ shutL Z [] p = true := shut_of (fun _ _ h => (clear3_ok h).2.2) fun _ h => (fewL_at h).2
end Lachesis.MegaMoe
