import Proofs.Snapshot.Sampling.Narrow
import Proofs.Snapshot.Sampling.Trees.Share

/-!
# How far a round's roundings may put it off

All of them come to less than `slack` (`base_slack`), and a random fraction that much off falls where the kernel's falls (`point`).
-/
namespace Lachesis.Samp
open Targets.FiTopkToppSampling Lachesis.Float

set_option maxRecDepth 4096

/-- How far a row of `n` numbers may put the kernel off, of 1. -/
noncomputable def slack (n : Nat) : ℝ := (n + 65536) / 2 ^ 32

/-- **All the roundings of a round** come to less than `slack`. -/
theorem base_slack {n m : Nat} (small : n < 2 ^ 31) (hm : 4096 * m < n + 4096) (hN : N ≤ 8 * m + 140) : base ^ N < 1 + slack n := by
  have : ((512 * N : Nat) : ℝ) < (n + 4096 + 512 * 140 : Nat) := by exact_mod_cast (by omega)
  push_cast at this
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  refine (base_pow (by omega)).trans_lt ?_
  unfold slack; linarith

/-- **The kernel's random target** is near the exact one, or 0 where that is hardly more than the least probability. -/
theorem target_near {t q u : Nat} (ht : t < 2 ^ 32) (hq : Pos q) (fq : q < 0x7F800000) (Q : real q ≤ 2 ^ 40) (T : Target t q u) :
    u < 0x7F800000 ∧ (real u = 0 ∧ real q * fraction t ≤ base ^ 2 * (1 / 2 ^ 126) ∨ Off 3 (real u) (real q * fraction t)) := by
  obtain ⟨x, r, h, h', ftz, h''⟩ := T
  obtain ⟨s, ⟨ps, fs, near⟩, one⟩ := fraction_near t
  obtain rfl := (one x r h).2 h'
  rw [Nat.mod_eq_of_lt ht] at near
  obtain ⟨n, e, hn, qn, -⟩ := real_num hq fq
  obtain ⟨m, p, hm, rm, -⟩ := real_num ps fs
  obtain ⟨w, R⟩ : ∃ w, f32.round .rn ftz false (.num false (n * m) 1 (e + p)) = some w := ⟨_, round_num ..⟩
  obtain rfl := (gives_iff (by simp only [List.map_cons, List.map_nil, Arith.eval, hn, hm]; rfl) R).mp h''
  have v : ((n * m : Nat) : ℝ) * 2 ^ (e + p) = real q * real r := by rw [zpow_add₀ two_ne_zero, ← qn, ← rm]; push_cast; ring
  have r1 : real r ≤ 2 := near.1.trans (by have := (fraction_unit ht).2; norm_num [base]; linarith)
  obtain ⟨fu, near'⟩ := round_near (by rw [v]; exact (mul_le_mul Q r1 (real_nonneg fs) (by norm_num)).trans (by norm_num)) R
  rw [v] at near'
  have near := near.mul (real_nonneg fq)
  exact ⟨fu, near'.imp (fun h => ⟨h.1, near.2.trans (mul_le_mul_of_nonneg_left h.2.2.le (base_nonneg 2))⟩) fun h => h.trans near⟩

/-- **A fraction of `M` near `y / M`** falls between `b` and `a`, if `y` is about at least `b`, and at most `a` or past `M`. -/
theorem point {b a M y G e : ℝ} (b0 : 0 ≤ b) (ba : b < a) (aM : a ≤ M) (y0 : 0 < y) (G1 : 1 ≤ G) (Ge : G < 1 + e) (lo : b ≤ G * y)
    (hi : y ≤ G * a ∨ a = M) : ∃ r, (0 ≤ r ∧ r < 1) ∧ |r - min y M / M| ≤ e ∧ b ≤ r * M ∧ r * M < a := by
  have M0 : 0 < M := by linarith
  have eM : 0 < e * M := mul_pos (by linarith) M0
  have h0 : 0 < min y M := lt_min y0 M0
  have hM : min y M ≤ M := min_le_right ..
  have up : b ≤ min y M + e * M := by
    have : b ≤ G * min y M := by rw [mul_min_of_nonneg _ _ (by linarith)]; exact le_min lo (by nlinarith)
    nlinarith
  have below : min y M - e * M < a := by
    rcases hi with h | rfl
    · have := min_le_left y M; nlinarith
    · linarith
  have in_ := max_lt ba below
  have hb := le_max_left b (min y M - e * M)
  have hy := le_max_right b (min y M - e * M)
  have near := max_le up (show min y M - e * M ≤ min y M + e * M by linarith)
  refine ⟨max b (min y M - e * M) / M, ⟨div_nonneg (by linarith) M0.le, (div_lt_one M0).mpr (by linarith)⟩, ?_,
    by rwa [div_mul_cancel₀ _ M0.ne'], by rwa [div_mul_cancel₀ _ M0.ne']⟩
  rw [← sub_div, abs_div, abs_of_pos M0, div_le_iff₀ M0, abs_le]
  constructor <;> linarith

end Lachesis.Samp
