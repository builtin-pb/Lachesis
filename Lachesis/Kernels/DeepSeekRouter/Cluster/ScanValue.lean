import Kernels.DeepSeekRouter.Cluster.Quotient

/-! # Arithmetic of an inclusive scan by doubling the distance

Through round n the lane holds the tile count over at most 2^n
consecutive experts ending at itself, truncated at its warp boundary. -/

namespace Lachesis.Router.Cluster.Values
open Front

variable {g : Gate} {A B : Launched} {k : KLaunch}

def scanValue (V : Values k) (e n : Nat) :=
  upTo k V.expert (e+1) - upTo k V.expert (max (e/32*32) (e+1 - 2^n))

theorem scan_bound (V : Values k) {e : Nat} (he : e < 256) (n : Nat) :
    V.scanValue e n ≤ capacity k :=
  (Nat.sub_le _ _).trans (V.up_bound he)

theorem scan_small (V : Values A.ℓ) (c : Call g A B) {e : Nat} (he : e < 256) (n : Nat) :
    V.scanValue e n < 2^32 := (V.scan_bound he n).trans_lt ((room c).trans_lt (by decide))

theorem scan_init (V : Values k) (e : Nat) :
    V.scanValue e 0 = tilesOf k V.expert e := by
  rw [scanValue,show max (e/32*32) (e+1-2^0) = e by omega,V.up_succ]
  omega

theorem scan_left (V : Values k) {e n : Nat} (hl : e%32 < 2^n) :
    V.scanValue e (n+1) = V.scanValue e n := by
  unfold scanValue
  rw [Nat.pow_succ,show max (e/32*32) (e+1-2^n*2) = max (e/32*32) (e+1-2^n) by omega]

theorem scan_both (V : Values k) {e n : Nat} (hl : 2^n ≤ e%32) :
    V.scanValue e (n+1) = V.scanValue (e-2^n) n + V.scanValue e n := by
  let w := e/32*32
  let d := 2^n
  have eq : (e-d)/32*32 = w := by
    have up : (e-d)/32 ≤ e/32 := Nat.div_le_div_right (Nat.sub_le e d)
    unfold w d at *
    omega
  have h₁ : max w (e+1-d) = e-d+1 := by unfold w d; omega
  have h₂ : max w (e+1-d*2) = max w (e-d+1-d) := by unfold w d; omega
  have lo := V.up_mono (show max w (e+1-d*2) ≤ e-d+1 by unfold w d; omega)
  have hi := V.up_mono (show e-d+1 ≤ e+1 by omega)
  unfold scanValue
  rw [Nat.pow_succ]
  change upTo k V.expert (e+1) - upTo k V.expert (max w (e+1-d*2)) =
    upTo k V.expert (e-d+1) - upTo k V.expert (max ((e-d)/32*32) (e-d+1-d)) +
    (upTo k V.expert (e+1) - upTo k V.expert (max w (e+1-d)))
  rw [eq,← h₂,h₁]
  omega

theorem scan_done (V : Values k) (e : Nat) :
    V.scanValue e 5 = upTo k V.expert (e+1) - upTo k V.expert (e/32*32) := by
  rw [scanValue,max_eq_left (by omega)]

theorem scan_warp (V : Values k) (w : Nat) :
    V.scanValue (w*32+31) 5 = upTo k V.expert ((w+1)*32) - upTo k V.expert (w*32) := by
  rw [V.scan_done,show (w*32+31)/32 = w by omega,show w*32+31+1 = (w+1)*32 by omega]

end Lachesis.Router.Cluster.Values
