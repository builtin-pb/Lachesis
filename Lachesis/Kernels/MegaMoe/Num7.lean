import Kernels.MegaMoe.Num6

/-! # The first two parts of the layer's numbers, for a run that ends -/

namespace Lachesis.MegaMoe.Num
open Lachesis.MegaMoe Front Warp Exec World

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

/-- **Between the products stands what the layer asks** (`Layer.first`). -/
theorem layer_first (hx : (k.prog d).Executes W.runs W.H) (hc : (k.prog d).Complete W.runs) {p x : Nat} (A : W.At p x) : ∃ mid, Middle W p mid ∧ ∀ c < 64, ∀ g u : List Nat, (List.range 32).mapM (fun j => firstSum k d C (C.expert x) x (gate c j)) = some g → (List.range 32).mapM (fun j => firstSum k d C (C.expert x) x (gate c j + 8)) = some u →
    Inner g u (number k d (inBuffer k 192244992 + 4 * x)) (mid c).1 (mid c).2 := by
  obtain ⟨h1, h2, -⟩ := seeded_all hx hc A
  exact mid_numbers hx hc A (first_shown A (fun j hj => by have := h1 j hj; rwa [offs, offs] at this) fun c hc => by have := h2 c hc; rwa [offs, offs] at this)

/-- **And among the results the second product, rounded once** (`Layer.second`). -/
theorem layer_second (hx : (k.prog d).Executes W.runs W.H) (hc : (k.prog d).Complete W.runs) {p x : Nat} {mid : Nat → List Nat × Nat} (A : W.At p x) (M : Middle W p mid) : ∀ h < 2048, ∀ v, secondSum k d C (C.expert x) mid h = some v →
    ∃ a < 2 ^ 16, Narrow v a ∧ ∀ b < 2, W.Wrote (buf (300532992 + 4096 * x + 2 * h + b)) (bits a (8 * b) 8) := sum_numbers hx hc A (second_shown A M)
end Lachesis.MegaMoe.Num
#print axioms Lachesis.MegaMoe.Num.layer_first
#print axioms Lachesis.MegaMoe.Num.layer_second
