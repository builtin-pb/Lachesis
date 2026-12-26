import Kernels.GemmFp4.Transfer
import Kernels.GemmFp4.Strip
import Kernels.GemmFp4.Mapped

/-! # Every tensor copy uses the tensor map at its parameter address -/
namespace Lachesis.GemmFp4
open Front Static
open Flow (State Took Can)
set_option maxRecDepth 30000
set_option maxHeartbeats 450000

variable {ℓ : KLaunch} {t : Thread ℓ} {s z : State} {r : StepOut Loc}

theorem Contract.maps' (h : Contract ℓ text.program) : ℓ.maps.lookup 4398047297536 = some (numbers (tensor ℓ text.program 2) (M ℓ) (K ℓ)) ∧
    ℓ.maps.lookup 4398047821824 = some (numbers (tensor ℓ text.program 4) (N ℓ) (K ℓ)) ∧
    ℓ.maps.lookup 4398048346112 = some (factors (tensor ℓ text.program 6) (M ℓ) (K ℓ)) ∧
    ℓ.maps.lookup 4398048870400 = some (factors (tensor ℓ text.program 8) (N ℓ) (K ℓ)) ∧
    ℓ.maps.lookup 4398049394688 = some (output (tensor ℓ text.program 10) (M ℓ) (N ℓ)) := by
  obtain ⟨a,b,c,d,e⟩ := params
  rw [← a,← b,← c,← d,← e]; exact h.maps.2


theorem copy_step {i p k : Nat} {x : Nat → Nat}
    (h : Contract ℓ text.program) (a : ℓ.Admits text.program)
    (strip' : p = 830 → k < 8) {dw sw : Win} {dst src : Src Reg}
    {sz : Span Reg} {mb cm : Option (Src Reg)} {g : Bool}
    (line : call ℓ (rank t) t.2.val (pair t) i k x p = .cpBulk dw sw dst src sz mb cm g) :
    Can ((ℓ.prog text.program).env t) s (.cpBulk dw sw dst src sz mb cm g) ∧
    ∀ r z, Took ((ℓ.prog text.program).env t) s (.cpBulk dw sw dst src sz mb cm g) r z →
      r.fails = false ∧ z.regs = s.regs := by
  have maps := h.maps'
  have five (n : Nat) : n % 5 < 5 := Nat.mod_lt _ (by decide)
  revert strip' line
  by_lines intro strip' line; cases line
  all_goals
    refine ⟨?_,fun r z v => clean_copy ?_ v⟩
    case refine_2 =>
      change (ℓ.maps.lookup _).isSome
      first
        | exact Option.isSome_iff_exists.mpr ⟨_,maps.1⟩
        | exact Option.isSome_iff_exists.mpr ⟨_,maps.2.1⟩
        | exact Option.isSome_iff_exists.mpr ⟨_,maps.2.2.1⟩
        | exact Option.isSome_iff_exists.mpr ⟨_,maps.2.2.2.1⟩
        | exact Option.isSome_iff_exists.mpr ⟨_,maps.2.2.2.2⟩
  · exact h.numbers_load a (five _) maps.1 (h.inputs (tensor ℓ text.program 2, M ℓ * (K ℓ / 2)) (by simp [loaded])) (by unfold bufA; omega) (by omega) (by unfold bufA; omega)
  · exact h.numbers_load a (five _) maps.2.1 (h.inputs (tensor ℓ text.program 4, N ℓ * (K ℓ / 2)) (by simp [loaded])) (by unfold bufB; omega) (by omega) (by unfold bufB; omega)
  · exact h.factors_load a (five _) maps.2.2.1 (h.inputs (tensor ℓ text.program 6, 512 * (tiles (M ℓ) 128 * tiles (K ℓ) 64)) (by simp [loaded])) (by unfold bufSA; omega) (by unfold bufSA; omega)
  · exact h.factors_load a (five _) maps.2.2.2.1 (h.inputs (tensor ℓ text.program 8, 512 * (tiles (N ℓ) 128 * tiles (K ℓ) 64)) (by simp [loaded])) (by unfold bufSB; omega) (by unfold bufSB; omega)
  · exact h.factors_load a (five _) maps.2.2.2.1 (h.inputs (tensor ℓ text.program 8, 512 * (tiles (N ℓ) 128 * tiles (K ℓ) 64)) (by simp [loaded])) (by unfold bufSB; omega) (by unfold bufSB; omega)
  have hk := strip' rfl
  have : strip i k < 8 := by unfold strip; split <;> omega
  have four : k % 4 < 4 := Nat.mod_lt _ (by decide)
  have r := rank_lt t
  have row : tileOf ℓ (pair t) i % high ℓ < high ℓ := Nat.mod_lt _ (by have := h.sizes; unfold high tiles; omega)
  have col : tileOf ℓ (pair t) i / high ℓ % wide ℓ < wide ℓ := Nat.mod_lt _ (by have := h.sizes; unfold wide tiles; omega)
  generalize tileOf ℓ (pair t) i % high ℓ = y at row ⊢
  generalize tileOf ℓ (pair t) i / high ℓ % wide ℓ = x' at col ⊢
  have := h.sizes; have := h.small
  unfold high tiles at row; unfold wide tiles at col
  exact h.store a four (by omega) (by omega) (by omega)

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.copy_step
