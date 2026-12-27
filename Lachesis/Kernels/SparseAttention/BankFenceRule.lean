import Kernels.SparseAttention.MemoryFences
import Kernels.SparseAttention.Soft

/-! # The first actions after the issuer and rotary waits

For the first rotary tile there may be one more wait before the proxy
fence. Neither lane may issue any work in these short sequences. -/

namespace Lachesis.SparseAttention.Memory.Fences
open Front

def need : Option MbOp → List Fence
  | some (.wait o _) =>
    if o = 229536 then [.proxy (.sp .shared),.thread .release .cta,.tcAfter]
    else if o = 229400 ∨ o = 229408 ∨ o = 229552 then [.thread .release .cta]
    else if o = 229456 ∨ o = 229424 then [.proxy (.sp .shared)]
    else []
  | _ => []

inductive Ahead : List Fence → Tree → Prop
  | nil {q} : Ahead [] q
  | fence {f fs q} (more : Ahead fs q) : Ahead (f :: fs) (Tree.fence f q)
  | wait {c o p fs q} (more : Ahead fs q) : Ahead fs (Tree.wait c o p q)

def report : Option MbOp → Bool
  | some (.arrive o _ _) => o == 229536
  | _ => false

inductive Checks : Tree → Prop
  | done : Checks .done
  | step {a : Action} {next : Told → Pick → Tree}
      (signal : report a.tick = true → ∀ m u v r, a.effect m u v r → r.own = [[.issue .cpArrive]])
      (local_ : ∀ u v, Ahead (need a.tick) (next u v))
      (more : ∀ u v, Checks (next u v)) : Checks (.ask a next)

namespace Checks
variable {a : Action} {next : Told → Pick → Tree} {n : Nat} {q : Tree}

theorem pass (idle : (need a.tick,report a.tick) = ([],false)) (more : ∀ u v, Checks (next u v)) :
    Checks (.ask a next) :=
  .step (fun h => by rw [(Prod.mk.inj idle).2] at h;cases h)
    (fun _ _ => by rw [(Prod.mk.inj idle).1]; exact .nil) more


theorem plain (idle : (need a.tick,report a.tick) = ([],false)) (more : Checks q) :
    Checks (.ask a fun _ _ => q) := pass idle (fun _ _ => more)

theorem batch {f : Nat → Tree → Tree}
    (step : ∀ j < n, ∀ q, Checks q → Checks (f j q))
    (more : Checks q) : Checks ((List.range n).foldr f q) := by
  suffices ∀ xs : List Nat, (∀ j ∈ xs, j < n) → Checks (xs.foldr f q) from
    this _ fun _ hj => List.mem_range.mp hj
  intro xs
  induction xs with
  | nil => exact fun _ => more
  | cons j xs ih =>
    intro all
    exact step j (all _ (.head _)) _ (ih fun l hl => all l (.tail _ hl))

theorem response {c p i x : Nat} (more : Checks q) : Checks (Tree.response c p i x q) :=
  plain rfl (plain rfl (plain rfl more))

theorem exit : Checks Tree.exit := plain rfl .done

end Checks
end Lachesis.SparseAttention.Memory.Fences

