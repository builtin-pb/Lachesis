import Proofs.Router.Control

/-! # Common exit after routing

PC 689's conditional branch targets the next instruction. The flag's
value therefore does not affect progress to the final return.
-/

namespace Lachesis.Router

open Front

variable {ℓ : KLaunch} {d : KDecoded} {y : Challenge ℓ d}
  {m k δ flag : Nat}

theorem finish (h : Point y 688 m k δ [(76,flag)]) (hm : m = rounds y.t.2.val)
    (hb : 692+δ ≤ 800) : y.Finished := by
  router_alu h 1
  have h := h.branch (q := 690) (ε := δ) rfl rfl (by decide) (by omega)
    (by split <;> rfl) (by omega)
  exact h.exit hm hb

#print axioms finish

end Lachesis.Router
