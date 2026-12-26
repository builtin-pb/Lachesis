import Kernels.MegaMoe.Full

/-! # What an election gives a lane -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

/-- A record that has not failed is its step's. -/
theorem Epi.good_valid {t : Thread k} {j : Nat} {rc : Rec} (hr : (W.runs t)[j]? = some rc) (hf : rc.fails = false) : Valid (env k d t) (W.st t j) rc (W.st t (j + 1)) := by
  rcases (W.nx hr).next with hv | hf'
  · exact hv
  · rw [hf'.fail] at hf; cases hf

/-- **Every election gives the lane that the launch elects.** -/
theorem World.elect_led {t : Thread k} {j K x c : Nat} {m : Src Nat} (hK : line K = (none, .elect x c m)) (hne : x ≠ c) (hj : j < (W.runs t).length) (hp : W.Past t (j + 1)) (hpc : W.pc t j = K) : W.ρ t (j + 1) (ans K 0) = led k d t := by
  have hl : line (W.pc t j) = (none, .elect x c m) := (congrArg line hpc).trans hK
  have hr := List.getElem?_eq_getElem hj
  have hf := W.clean hp (Nat.lt_succ_self j) hr (by rw [hl]; rfl)
  obtain ⟨h1, -⟩ := elect_gives hj hl hne (Epi.good_valid hr hf) hf
  have h2 := (W.way t).gave hj (k := 0) (r := x) (by rw [show line (W.st t j).pc = _ from hl]; rfl) (by decide)
  rwa [show (W.st t j).pc = K from hpc, h1] at h2
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.elect_led
