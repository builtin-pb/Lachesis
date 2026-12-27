import Kernels.AllReduce.CountControl
import Kernels.AllReduce.Poll.Result
import Kernels.AllReduce.Norm.LoadShape

/-! # Where a norm can touch the eight buffers -/

namespace Lachesis.AllReduce
open Front

def offSlots (κ : Nat) (ls : List Location) : Prop :=
  ∀ o a b, (o, Loc.heap a b) ∈ ls → o = some κ ∧ 8 ≤ a ∧ a < 14

def apartSlots (κ : Nat) (r : Record) : Prop :=
  (∀ stage ∈ r.own, ∀ a, Ev.acc a ∈ stage → offSlots κ a.fp) ∧
  (∀ unit ∈ r.unit, ∀ a ∈ unit, offSlots κ a.fp)

namespace History
variable {S : Launches} {C : Calls} {H : History S C} (A : H.Control)

structure Control.NormPoll (t : S.Thread) where
  lo : Nat
  hi : Nat
  out : Actions
  V : Nat → Nat
  path : (A.path t).toTrack.Path lo hi out
  result : Poll.Result (S.prog.env t) 1
    (fun _ => Norm.ptr C (t.1.val%8) t.2.1.val t.2.2.val (A.first t)) out (fun _ => V) 1 4
  later : entry t.1.val + 20 < lo
  exit : ∀ {e q k}, H.X.ev e = .own t q k .exit → hi ≤ (A.path t).cut
  other : ∀ i < (A.path t).cut, i < lo ∨ hi ≤ i → apartSlots t.1.val ((A.path t).recd i)

end History
end Lachesis.AllReduce
