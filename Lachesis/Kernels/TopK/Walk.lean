import Kernels.TopK.Inside

/-! # The text's tree

`T0 F` is what a thread does, over the 872 points of the text where ways join or a loop begins and with `F` rounds for each loop (`Gen.lean`).
-/

namespace Lachesis.TopK
open Front

set_option Elab.async false
set_option maxHeartbeats 100000000
#walk

/-- **Every thread follows its tree.** -/
theorem follows {k : KLaunch} {d : KDecoded} (h : Setup k d) (t : Thread k) (F l : Nat) (hl : l ≤ F) : Sim (env k d t) (Ok k d t) l Qb (env k d t).start (T0 (k := k) (t := t) F) := by
  refine ((go0 h F l hl) _ ⟨rfl, fun x v hx => ?_⟩).up (by decide)
  rw [h.initial t]
  rcases x with _ | _ | _ | _ | x
  · exact hx
  · exact hx
  · exact hx
  · exact hx
  · simp [List.lookup] at hx
#print axioms follows
end Lachesis.TopK
