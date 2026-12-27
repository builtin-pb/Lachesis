import Kernels.GatedDelta.JournalOfJoined
import Kernels.GatedDelta.JournalOfState
import Kernels.GatedDelta.JournalOfProducts
import Kernels.GatedDelta.JournalOfOutput
import Kernels.GatedDelta.Walks

/-! # The journal of each block of the launch

In every history whose records so far have their checks, also one that
stopped short, the paths of a block's threads tell all that happened to
its mbarriers. -/

namespace Lachesis.GatedDelta
open Front
variable {k : KLaunch} {d : KDecoded}

/-- What is due to warp `w` of block `c` behind the common part of the text. -/
def dueOf (k : KLaunch) (c w : Nat) : List Beat := match role w with
  | .inverse => Inverse.due k c | .state => State.due k c w | .first => First.due k c
  | .second => Second.due k c | .loader => Loader.due k c | .output => Output.due k c

theorem walks_kept (h : Setup k d) : (walks h).toPaths.Kept (dueOf k) := by
  intro t
  change (bodyOf d t).Keeps t _
  have lt := h.wp_lt t
  unfold bodyOf dueOf
  cases hr : role (wp t) with
  | inverse => exact Inverse.keeps h (by unfold role at hr; split_ifs at hr; assumption)
  | state => exact State.keeps h (by unfold role at hr; split_ifs at hr; omega)
  | first => exact First.keeps h (by unfold role at hr; split_ifs at hr; assumption)
  | second => exact Second.keeps h (by unfold role at hr; split_ifs at hr; assumption)
  | loader => exact Loader.keeps h (by unfold role at hr; split_ifs at hr; assumption)
  | output => exact Output.keeps h (by unfold role at hr; split_ifs at hr; omega)

/-- **The journal of every block**: its entries are the tags of the threads' paths. -/
theorem Paths.Checked.journal {P : Paths k d} {H : History k d} {bs : Nat → Nat → List Beat} (hc : P.Checked H) (kept : P.Kept bs) :
    ∃ halt : ∀ t, P.Halt H t, ∀ c, ∃ J : Protocol.Journal H c, (∀ t, J.xs t = (halt t).tags) ∧ J.Sound ∧ J.Joined :=
  let halt t := (hc.halt t).some
  ⟨halt, fun c => ⟨Halt.journal halt kept c, fun _ => rfl, Halt.sound halt kept c, Halt.joined halt kept c⟩⟩

end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.walks_kept
#print axioms Lachesis.GatedDelta.Paths.Checked.journal
