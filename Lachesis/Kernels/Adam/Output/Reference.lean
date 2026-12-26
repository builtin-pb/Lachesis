import Model.Approx

/-!
# The exact FusedAdam update

TransformerEngine 0e5243c54c, `transformer_engine/common/multi_tensor/adam.cu:294–301,351–368`. The host supplies the correction factors (lines 637–641 and 724–728). Each is one when bias correction is disabled and otherwise the host's FP32 result for `1 - β^step`. The reference evaluates the device formula over the reals using the values passed to the device.

In `kernel.ptx`, lines 36–39 load the corrections, ε and learning rate. Lines 75–77 and 262–264 load the decay and the two βs. AdamW loads its four input words per element at lines 90–157, computes at 161–214 and stores at 218–252. L2 loads at 277–344, folds decay into the gradient and updates moments at 347–373, then corrects the moments, updates the parameter and stores at 379–441.
-/

namespace Lachesis.Adam

open Lachesis.Float (f32)

structure Settings (α : Type) where
  beta1 : α
  beta2 : α
  correction1 : α
  correction2 : α
  epsilon : α
  rate : α
  decay : α

structure Updated (α : Type) where
  p : α
  m : α
  v : α

structure Element (α : Type) extends Updated α where
  g : α

def Settings.map (f : α → β) (a : Settings α) : Settings β :=
  ⟨f a.beta1, f a.beta2, f a.correction1, f a.correction2, f a.epsilon, f a.rate, f a.decay⟩

def Element.map (f : α → β) (x : Element α) : Element β :=
  ⟨⟨f x.p, f x.m, f x.v⟩, f x.g⟩

/-- Decode a finite FP32 word as a real. The numeric premise requires finiteness. -/
noncomputable def real32 (w : Nat) : ℝ := (f32.ex false w).toRat

/-- L2 puts decay into the gradient before the two moment updates. AdamW adds it to the parameter update. -/
noncomputable def reference (adamw : Bool) (a : Settings ℝ) (x : Element ℝ) : Updated ℝ :=
  let g := if adamw then x.g else x.g + a.decay * x.p
  let m := a.beta1 * x.m + (1 - a.beta1) * g
  let v := a.beta2 * x.v + (1 - a.beta2) * g * g
  let direction := (m / a.correction1) / (Real.sqrt (v / a.correction2) + a.epsilon)
  let update := if adamw then direction + a.decay * x.p else direction
  ⟨x.p - a.rate * update, m, v⟩

end Lachesis.Adam
