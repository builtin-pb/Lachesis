import Kernels.FA4SplitContext.PartialAfter

/-! # Arithmetic executed in one split, from high to low key block -/

namespace Lachesis.FA4SplitContext.Partial
set_option maxRecDepth 4096
open FA4Causal (RowTale G Opens Moves Weighs Rescaled value)
open Lachesis.Float (bf16 f32)

def start (hi j : Nat) := 64*(hi-1-j)

structure Row (T : RowTale) (s lo hi : Nat) (X : Nat → Nat → Nat) (V : Nat → Nat) : Prop where
  first : Opens s (twice (X 0)) (T.top 0) (T.shift 0)
  next : ∀ j, j+1 < hi-lo → Moves s (twice (X (j+1))) (T.top j)
    (T.top (j+1)) (T.scale (j+1)) (T.shift (j+1))
  weigh : ∀ j < hi-lo, ∀ i < 64, Weighs s (T.shift j) (X j i) (T.prob j i) (T.half j i)
  sum0 : Summed none (T.prob 0) (T.sum 0)
  sums : ∀ j, j+1 < hi-lo → ∃ w, G .mul [T.sum j,T.scale (j+1)] w ∧
    Summed (some w) (T.prob (j+1)) (T.sum (j+1))
  out0 : Products 4 (T.half 0) (fun i => V (start hi 0+i)) 0 (T.out 0)
  outs : ∀ j, j+1 < hi-lo → ∃ w, Rescaled (T.scale (j+1)) (T.out j) w ∧
    Products 4 (T.half (j+1)) (fun i => V (start hi (j+1)+i)) w (T.out (j+1))

variable {T : RowTale} {s lo hi n : Nat} {X : Nat → Nat → Nat} {V : Nat → Nat}
  {t : Nat → ℝ} {B κ M : ℝ}

theorem Row.after (row : Row T s lo hi X V) (sz : Size B κ M)
    (pos : (f32.ex false s).pos) (run : lo < hi) (limit : ((hi-lo : Nat) : ℝ) ≤ B)
    (lower : start hi 0 < n) (upper : n ≤ start hi 0+64)
    (scores : ∀ j < hi-lo, Keyed s n (start hi j) t κ (X j))
    (values : ∀ j < hi-lo, ∀ i < 64, (bf16.ex false (V (start hi j+i))).fin ∧
      |value bf16 (V (start hi j+i))| ≤ M) :
    let last := hi-lo-1
    After t V s n (64*lo) (↑(hi-lo : Nat)) κ M (T.top last) (T.sum last) (T.out last) := by
  have all (j : Nat) (hj : j < hi-lo) :
      After t V s n (start hi j) (j+1) κ M (T.top j) (T.sum j) (T.out j) := by
    induction j with
    | zero =>
      rw [Nat.cast_zero,zero_add]
      exact Partial.first sz pos lower upper (values _ hj) (scores _ hj) row.first
        (row.weigh _ hj) row.sum0 row.out0
    | succ j ih =>
      have prev := ih (by omega)
      rw [show start hi j = start hi (j+1)+64 by unfold start; omega] at prev
      have lim : (j:ℝ)+1+1 ≤ B :=
        le_trans (by exact_mod_cast (show j+1+1 ≤ hi-lo by omega)) limit
      obtain ⟨_,mul,sum⟩ := row.sums j hj
      obtain ⟨_,rescale,prod⟩ := row.outs j hj
      rw [Nat.cast_succ]
      exact Partial.next sz pos (by positivity) lim prev (values _ hj) (scores _ hj)
        (row.next j hj) (row.weigh _ hj) mul sum rescale prod
  intro last
  have value := all last (by unfold last; omega)
  rw [show start hi last = 64*lo by unfold start last; omega,
    show (last:ℝ)+1 = (↑(hi-lo : Nat):ℝ) by
      exact_mod_cast (show last+1 = hi-lo by unfold last; omega)] at value
  exact value

end Lachesis.FA4SplitContext.Partial
