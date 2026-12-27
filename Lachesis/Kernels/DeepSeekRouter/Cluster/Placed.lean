import Kernels.DeepSeekRouter.Cluster.MapEvents
import Kernels.DeepSeekRouter.Cluster.PadBounds
import Kernels.DeepSeekRouter.Inverse

/-! # A shared offset and a local ticket identify the same place -/

namespace Lachesis.Router.Cluster
open Front

variable {g : Gate} {S : Launches} {A B : Launched} {t : S.Thread}
    {V : Values A.ℓ} {d : Contribution} {u : Word}

theorem tile_pos (c : Call g A B) : 0 < tile A.ℓ := by have := tactic_bounds c; omega

theorem Values.first_bound (V : Values A.ℓ) {e : Nat} (he : e ≤ 256) :
    first A.ℓ V.expert e ≤ capacity A.ℓ * tile A.ℓ :=
  Nat.mul_le_mul_right _ (V.up_bound he)

theorem Values.place_bound (V : Values A.ℓ) (c : Call g A B) {i : Nat}
    (hi : i < 8*rows A.ℓ) (he : V.expert i < 256) :
    V.place i < capacity A.ℓ * tile A.ℓ :=
  (V.place_before hi c.tokens.2 he).trans_le
    ((V.stop_le (tile_pos c)).trans (V.first_bound he))

theorem placed_eq (H : History g S A B) (ht : t.1.val = 1)
    (hs : slot t < 8*rows A.ℓ) (he : d.high.bits < 256)
    (id : d.high.bits = V.expert (slot t)) (ticket : d.ticket = V.ticket (slot t))
    (base : u.value = V.base (rank t) d.high.bits) :
    placed d u = V.place (slot t) := by
  have h := (V.place_bound H.contract hs (id ▸ he)).trans_le (padLimit H.contract)
  rw [placed,ticket,base,id,← (slot_bound H ht).2.1,Nat.add_comm]
  exact Nat.mod_eq_of_lt (show V.place (slot t) < 2^32 by omega)

theorem token_eq (H : History g S A B) (ht : t.1.val = 1)
    (hs : slot t < 8*rows A.ℓ) (he : d.high.bits < 256)
    (id : d.high.bits = V.expert (slot t)) (ticket : d.ticket = V.ticket (slot t))
    (base : u.value = V.base (rank t) d.high.bits)
    {r : Record} (out : TokenStore t A.ℓ (placed d u) r) :
    r = writeAt t A.ℓ .tokenAt (V.place (slot t)) (slot t/8) := by
  rw [placed_eq H ht hs he id ticket base] at out
  exact out.2 ((V.place_bound H.contract hs (id ▸ he)).trans (Nat.lt_succ_self _))

end Lachesis.Router.Cluster
