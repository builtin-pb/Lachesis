import Proofs.Snapshot.Fp4Gemm.Ready.Places
import Proofs.Snapshot.Fp4Gemm.Ready.Kinds

/-! # Every call of a tape has a step

The operands are numbers, so that whether a call has a step is arithmetic on the launch. Three things of the state remain: a
hinted copy names a policy the thread may use and the halves of the cluster barrier alternate (`Fit`), and the warp's elections
have a lane left to pick (`Eligible`). -/
namespace Lachesis.Fp4
open Front Static Project Project.Defined Flow

variable {ℓ : KLaunch} {t : Thread ℓ} {win : Bool} {s : State}

local notation "Eₜ" => Prog.env (ℓ.prog program) t

section
variable (h : Host ℓ) {i k p : Nat} {x : Nat → Nat}
include h

theorem prologue_can (el : Eligible s) (fit : Fit s (prologue ℓ (rank t) t.2.val (pair t) i p)) : Can Eₜ s (prologue ℓ (rank t) t.2.val (pair t) i p) := by
  revert fit
  unfold prologue
  split <;> intro fit <;> with_reducible first
    | exact passed (by decide)
    | exact shared
    | exact h.voted el
    | exact h.readied (by decide) (by decide) (by decide)
    | exact arrived fit
    | exact joined fit
    | exact h.can_alpha
    | exact fenced
    | exact h.prefetches (by decide)

theorem loader_can (el : Eligible s) (fit : Fit s (loader ℓ (rank t) (pair t) i k x p)) : Can Eₜ s (loader ℓ (rank t) (pair t) i k x p) := by
  have five (n : Nat) : n % 5 < 5 := Nat.mod_lt _ (by decide)
  have maps := h.maps'
  revert fit
  unfold loader
  split <;> intro fit <;> with_reducible first
    | exact shared
    | exact h.voted el
    | exact h.waited (by unfold empty'; omega) (by unfold empty'; omega)
    | exact h.posted .own (by unfold full'; omega) (by unfold full'; omega)
    | exact hinted fit
    | exact created
    | exact h.numbers_load (five _) maps.1 (h.held _ (by simp [loaded])) (by unfold bufA; omega) (by omega) (by unfold bufA; omega)
    | exact h.numbers_load (five _) maps.2.1 (h.held _ (by simp [loaded])) (by unfold bufB; omega) (by omega) (by unfold bufB; omega)
    | exact h.factors_load (five _) maps.2.2.1 (h.held _ (by simp [loaded])) (by unfold bufSA; omega) (by unfold bufSA; omega)
    | exact h.factors_load (five _) maps.2.2.2.1 (h.held _ (by simp [loaded])) (by unfold bufSB; omega) (by unfold bufSB; omega)

theorem multiplier_can (el : Eligible s) : Can Eₜ s (multiplier ℓ (rank t) (pair t) i k p) := by
  have five (n : Nat) : n % 5 < 5 := Nat.mod_lt _ (by decide)
  unfold multiplier
  split <;> with_reducible first
    | exact shared
    | exact h.voted el
    | (unfold factorA; exact h.factor (by decide) (lines.1 _ (five _) _ (by decide)))
    | (unfold factorB; exact h.factor (by decide) (lines.2 _ (five _) _ (by decide)))
    | exact h.waited (by unfold full'; omega) (by unfold full'; omega)
    | exact h.waited (by decide) (by decide)
    | exact h.commitBoth (by unfold empty'; omega) (by unfold empty'; omega)
    | exact h.commitBoth (by decide) (by decide)
    | exact h.multiply (five _) (by decide) (by decide) (by decide)
    | exact h.peeked (by decide) (by decide)
    | exact bars (by decide)
    | exact fenced

theorem epilogue_can (strip' : p = 734 ∨ p = 830 → t.2.val < 128 ∧ k < 8) (fit : Fit s (epilogue ℓ (rank t) t.2.val (pair t) i k x p)) :
    Can Eₜ s (epilogue ℓ (rank t) t.2.val (pair t) i k x p) := by
  have four : k % 4 < 4 := Nat.mod_lt _ (by decide)
  have r := rank_lt t
  revert fit
  unfold epilogue
  split <;> intro fit <;> with_reducible first
    | exact shared
    | exact h.granted
    | exact frees
    | exact Can.relinquish
    | exact h.waited (by decide) (by decide)
    | exact h.peeked (by decide) (by decide)
    | exact h.can_mapa (by decide) (by omega)
    | exact h.posted (.pair _ (by omega)) (by decide) (by decide)
    | exact h.keeps four (by decide) (by decide)
    | exact hinted fit
    | exact bars (by decide)
    | exact fenced
    | exact waitsTc
    | exact committed
    | exact awaited
    | exact exits
    | skip
  · obtain ⟨tid,hk⟩ := strip' (.inl rfl)
    have : strip i k < 8 := by unfold strip; split <;> omega
    rw [Nat.add_assoc]
    exact fetched tid (by decide) (by omega)
  · obtain ⟨_,hk⟩ := strip' (.inr rfl)
    have : strip i k < 8 := by unfold strip; split <;> omega
    have row : tileOf ℓ (pair t) i % high ℓ < high ℓ := Nat.mod_lt _ (by have := h.sizes; unfold high tiles; omega)
    have col : tileOf ℓ (pair t) i / high ℓ % wide ℓ < wide ℓ := Nat.mod_lt _ (by have := h.sizes; unfold wide tiles; omega)
    generalize tileOf ℓ (pair t) i % high ℓ = a at row ⊢
    generalize tileOf ℓ (pair t) i / high ℓ % wide ℓ = b at col ⊢
    have := h.sizes; have := h.small
    unfold high tiles at row; unfold wide tiles at col
    exact h.store four (by omega) (by omega) (by omega)

end

/-- **Every call of a tape has a step**, whatever the state it is made in, as long as it is `Fit` for the call. -/
theorem can (h : Host ℓ) {c : Slot} (hc : c ∈ tape t win) (el : Eligible s) (fit : Fit s (callAt t c.spot (data s))) :
    Can Eₜ s (callAt t c.spot (data s)) := by
  have at_ := strip_at h hc
  unfold callAt call at *
  split_ifs at * with a b c
  · exact prologue_can h el fit
  · exact loader_can h el fit
  · exact multiplier_can h el
  · exact epilogue_can h at_ fit

end Lachesis.Fp4
