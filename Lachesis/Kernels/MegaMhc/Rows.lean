import Kernels.MegaMhc.NormRuns
import Kernels.MegaMhc.ProductRun
import Kernels.MegaMhc.Saves
import Kernels.MegaMhc.ScaleGain
import Kernels.MegaMhc.ScaleFinal

/-! # A row of the results

`Ways.row`: in a launch that all have left, a row's outputs are what one calculation gives of its inputs. -/

namespace Lachesis.MegaMhc
open Front Flow Exec

theorem SplitSquares.lt {s n : Nat} {f : Nat → Nat → Nat → Nat → Prop} {v : Nat} (h : SplitSquares s n f v) : v < 2 ^ 32 := by
  obtain ⟨_, ⟨z, -, h2, h3⟩, -⟩ := h
  exact h2 ▸ (h3 1 (by omega)).lt
theorem Product.lt {a : RowInput} {b : RowOutput} {s j v : Nat} (h : Product a b s j v) : v < 2 ^ 32 := by
  obtain ⟨z, -, h2, h3⟩ := h
  exact h2 ▸ (h3 127 (by omega)).1
theorem Scaling.Sinkhorn.lt {n eps : Nat} {l o : Nat → Nat → Nat} (h : Scaling.Sinkhorn n eps l o) {i j : Nat} (hi : i < 4) (hj : j < 4) : o i j < 2 ^ 32 := by
  obtain ⟨seed, first, -, h1, z, e0, e1, h2⟩ := h
  have key : ∀ {x y : Nat → Nat → Nat}, (∀ j < 4, Scaling.Rescale eps [1, 2] (fun i => x i j) (fun i => y i j)) → y i j < 2 ^ 32 := fun h => by
    obtain ⟨_, -, h⟩ := h j hj
    obtain ⟨_, _, -, -, h⟩ := h i hi
    exact h.lt
  cases hn : n - 1 with
  | zero => rw [hn] at e1; rw [← e1, e0]; exact key h1
  | succ m =>
    obtain ⟨_, -, h3⟩ := h2 m (by omega)
    rw [hn] at e1; rw [← e1]; exact key h3

namespace Ways
variable {S : Launches} {X : Run S} (W : Ways X) (κ : Fin S.launches.length)

/-- What the launch leaves for row `R`, but for the hidden states. -/
noncomputable def left (R : Nat) (y : Nat → Nat) : RowOutput where
  residual := W.resid κ R
  pre := fun i => mixWord (input S.launches[κ].ℓ R).iters (W.mixLast κ R) (W.mixAt κ R) i
  post := fun i => mixWord (input S.launches[κ].ℓ R).iters (W.mixLast κ R) (W.mixAt κ R) (4 + i)
  comb := fun i j => mixWord (input S.launches[κ].ℓ R).iters (W.mixLast κ R) (W.mixAt κ R) (8 + 4 * i + j)
  y := y

variable {W κ}

/-- What the splits give of row `R`. -/
theorem row_splits (hall : ∀ u i, X.Here u i) (h : ∀ u : Threads S, u.1 = κ → X.Left u) {R : Nat} (hR : R < Job.rows ⟨S, κ⟩) (y : Nat → Nat) :
    Post (input S.launches[κ].ℓ R) (W.left κ R y) (W.resid κ R 4) ∧
    (∀ s < 20, SplitSquares s 4 (fun h r c d => FP .fma [wide ((W.left κ R y).residual r h), wide ((W.left κ R y).residual r h), c] d) (W.squareAt κ (20 * (R / 64) + s) (R % 64))) ∧
    (∀ s < 20, SplitSquares s 1 (fun h _ => AddSquare (W.resid κ R 4 h)) (W.x1SquareAt κ (20 * (R / 64) + s) (R % 64))) ∧
    ∀ j < 24, ∀ s < 20, Product (input S.launches[κ].ℓ R) (W.left κ R y) s j (W.productAt κ (20 * (R / 64) + s) (R % 64) j) := by
  obtain ⟨t, ht⟩ : ∃ t, t = R / 64 := ⟨_, rfl⟩
  have run := fun s (hs : s < 20) => split_run (W := W) h (d := 20 * t + s) (by omega) (b := fun i => W.left κ (64 * t + i) y) (x1 := fun i => W.resid κ (64 * t + i) 4) (fun i hi h' hh => by
    have e : ∀ r, W.resid κ (64 * t + i) r (256 * ((20 * t + s) % 20) + h') = W.halfAt κ (20 * t + s) r i h' := fun r => by
      unfold resid
      rw [show 20 * ((64 * t + i) / 64) + (256 * ((20 * t + s) % 20) + h') / 256 = 20 * t + s by omega, show (64 * t + i) % 64 = i by omega, show (256 * ((20 * t + s) % 20) + h') % 256 = h' by omega]
    exact ⟨fun r _ => e r, e 4⟩)
  have T := tile_numbers (a := fun i => Job.row ⟨S, κ⟩ (64 * t + i)) (b := fun i => W.left κ (64 * t + i) y) (x1 := fun i => W.resid κ (64 * t + i) 4) (sq := fun i s => W.squareAt κ (20 * t + s) i) (sx := fun i s => W.x1SquareAt κ (20 * t + s) i) (fun s hs => by
    have := run s hs
    rw [show (20 * t + s) % 20 = s by omega, show (20 * t + s) / 20 = t by omega] at this
    exact ⟨_, _, _, _, _, _, _, _, _, this⟩) (i := R % 64) (by omega)
  have hrow : Job.row ⟨S, κ⟩ R = input S.launches[κ].ℓ R := ite_eq_left hR
  rw [show 64 * t + R % 64 = R by omega, hrow] at T
  rw [← ht]
  refine ⟨T.1, T.2.1, T.2.2, fun j hj s hs => ?_⟩
  have := product_run W.begun hall h (d := 20 * t + s) (i := R % 64) (j := j) (r0 := R) (by omega) (by omega) hj (b := W.left κ R y) fun r hr h' hh => by
    have := (run s hs).cells (p := R % 64 / 16) (i := R % 64 % 16) (r := r) (h := h') (by omega) (by omega) hr hh
    rwa [show 64 * t + (16 * (R % 64 / 16) + R % 64 % 16) = R by omega] at this
  rwa [show (20 * t + s) % 20 = s by omega] at this

/-- **Each row's outputs are what one calculation gives of its inputs.** -/
theorem row (W : Ways X) (hall : ∀ u i, X.Here u i) (h : ∀ u : Threads S, u.1 = κ → X.Left u) {R : Nat} (hR : R < Job.rows ⟨S, κ⟩) :
    Row X.H κ S.launches[κ].ℓ R := by
  obtain ⟨P, hP⟩ : ∃ P, P = R / 2 := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = R % 2 := ⟨_, rfl⟩
  have hPr : 2 * P + r = R := by omega
  obtain ⟨s, hs⟩ : ∃ s, s = decide (2 * P + 1 < Job.rows ⟨S, κ⟩) := ⟨_, rfl⟩
  have hrs : r = 1 → s = true := fun h => by rw [hs, decide_eq_true_eq]; omega
  -- the hidden states
  have N := fun p (h3 : p < 3) => norm_run (W := W) h (P := P) (by omega) h3 hs (fun r hr hR i hi => ((row_splits hall h hR fun _ => 0).2.2.1 i hi).lt) fun R _ h' hh q hq a hc wa la => W.x1_saved hh hq hc la wa
  obtain ⟨ρ, N⟩ : ∃ ρ : Nat → Nat → Valuation, ∀ p < 3, (∀ R, NormRun (input S.launches[κ].ℓ R) p s (fun r i => W.x1SquareAt κ (20 * ((2 * P + r) / 64) + i) ((2 * P + r) % 64)) (fun r h => W.resid κ (2 * P + r) 4 h) (ρ p)) ∧
      ∀ r < 2, 2 * P + r < Job.rows ⟨S, κ⟩ → ∀ m < packs (p + 1) - packs p, ∀ i < 256, Output X.H κ .y 2 ((2 * P + r) * 5120 + (256 * (packs p + m) + i)) (normWord p s (ρ p) r m i) :=
    ⟨fun p => if h3 : p < 3 then (N p h3).choose else fun _ _ => 0, fun p h3 => by simp only [dite_eq_left h3]; exact (N p h3).choose_spec⟩
  obtain ⟨y, hy⟩ : ∃ y : Nat → Nat, ∀ p < 3, ∀ m < packs (p + 1) - packs p, ∀ i < 256, y (256 * (packs p + m) + i) = normWord p s (ρ p) r m i := by
    refine ⟨fun h => let p := if h / 256 < 6 then 0 else if h / 256 < 13 then 1 else 2; normWord p s (ρ p) r (h / 256 - packs p) (h % 256), fun p h3 m hm i hi => ?_⟩
    dsimp only
    rw [show (256 * (packs p + m) + i) / 256 = packs p + m by omega, show (256 * (packs p + m) + i) % 256 = i by omega]
    have : (if packs p + m < 6 then 0 else if packs p + m < 13 then 1 else 2) = p := by interval_cases p <;> simp only [packs] at hm ⊢ <;> split_ifs <;> omega
    rw [this, Nat.add_sub_cancel_left]
  obtain ⟨T1, T2, T3, T4⟩ := row_splits (W := W) hall h hR y
  have M := mix_run (W := W) h hR (fun s hs => (T2 s hs).lt) fun j hj s hs => (T4 j hj s hs).lt
  obtain ⟨v, m1, m2, m3⟩ := M.numbers (b := W.left κ R y) T2 T4 (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ _ _ => rfl
  have K := m3 (fun i j => v (8 + 4 * i + j)) fun _ _ _ _ => rfl
  refine ⟨W.left κ R y, fun i j => v (8 + 4 * i + j), ⟨W.resid κ R 4, v, T1, ⟨_, T3, fun p h3 => ?_⟩, m1, m2, fun _ _ _ _ => rfl, K⟩, Scaling.gain_of M.iters K, Scaling.accurate_of K, fun h' hh => ?_, fun i hi => ⟨?_, ?_, fun q hq => ?_, fun h' hh => ?_⟩⟩
  · have := ((N p h3).1 R).numbers (r := r) (by omega) hrs (y := y) (hy p h3)
    simp only [hPr] at this
    exact this
  · obtain ⟨p, m, h3, hm, e⟩ : ∃ p m, p < 3 ∧ m < packs (p + 1) - packs p ∧ h' / 256 = packs p + m := by
      by_cases h1 : h' / 256 < 6
      · exact ⟨0, h' / 256, by omega, by simp only [packs]; omega, by simp only [packs]; omega⟩
      by_cases h2 : h' / 256 < 13
      · exact ⟨1, h' / 256 - 6, by omega, by simp only [packs]; omega, by simp only [packs]; omega⟩
      · exact ⟨2, h' / 256 - 13, by omega, by simp only [packs]; omega, by simp only [packs]; omega⟩
    have := (N p h3).2 r (by omega) (by omega) m hm (h' % 256) (by omega)
    rw [← hy p h3 m hm _ (by omega), hPr, ← e, show 256 * (h' / 256) + h' % 256 = h' by omega] at this
    exact this
  · obtain ⟨_, _, -, g, -, -⟩ := m2 i hi
    exact mix_out h hR (l := i) (by omega) (by rw [ite_eq_left hi]) (by rw [ite_eq_left hi]) g.lt
  · obtain ⟨_, _, -, -, -, g⟩ := m2 i hi
    exact mix_out h hR (l := 4 + i) (by omega) (by rw [ite_eq_right (by omega), ite_eq_left (by omega)]) (by rw [ite_eq_right (by omega), ite_eq_left (by omega)]; omega) g.lt
  · exact mix_out h hR (l := 8 + 4 * i + q) (by omega) (by rw [ite_eq_right (by omega), ite_eq_right (by omega)]) (by rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega) (K.lt hi hq)
  · refine ⟨by change W.resid κ R i h' < _; unfold resid halfAt postOut; exact bits_half _ _, fun q hq => ?_⟩
    obtain ⟨e, _, _, _, _, _, U, -, s1, s2⟩ := W.outputs h (b := .newResidual) (o := 2 * ((4 * R + i) * 5120 + h') + q) (.inl rfl) (by simp only [Buf.bytes]; omega)
    rw [bits_byte]
    refine ⟨e, s1, s2, W.residual_saved hh hq (fun ⟨_, _, hi⟩ => ?_) s1.1 hi s1.2.1⟩
    obtain ⟨-, -, t, ht, -⟩ := s1
    simp [Exec.thOf, hi] at ht
end Ways
end Lachesis.MegaMhc
