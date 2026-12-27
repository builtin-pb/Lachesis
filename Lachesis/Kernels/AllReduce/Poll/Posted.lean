import Kernels.AllReduce.OrderHang
import Kernels.AllReduce.Ring.Drift

/-!
# The sender at a blocked slot

By the time the push can poll, every peer of its round has sent its
shard. At a norm poll the broadcasts have all been performed by the
earlier push round. No assumption about the later calls is needed.
-/

namespace Lachesis.AllReduce
open Front Exec

variable {S : Launches} {C : Calls} {j r b s a l : Nat}

theorem Route.bounds {ds : List KDecoded} (u : Route C j r b s a l) (hc : Contract C S ds) :
    b < 3*C.size ∧ b%4 = 0 := by
  have := (hc.rows _ (List.mem_of_getElem? u.active)).2
  cases u with
  | @shard rowNum q laneNum w row source lane word _ eq =>
    rw [eq,Calls.shardSlot]
    have := hc.slot_in (j:=j) (p:=0) (row:=rowNum / 8 * 8 + s) (by decide) (by omega) lane
    omega
  | @sum rowNum laneNum w row lane word eq =>
    rw [eq,Calls.sumSlot]
    have := hc.slot_in (j:=j) (p:=1) (row:=rowNum) (by decide) (by omega) lane
    omega

namespace Stall

variable (σ : Stall S C)

structure Posted (B : σ.H.Slots) (k : Nat) : Prop where
  shard : ∀ {j n row lane s w} {t : S.Thread}, C.rows[j]? = some n →
    row < n → lane < 896 → s < 8 → w < 4 → t.1.val = push j s → t.2.1.val % n = row →
    128*(t.2.1.val/n)+t.2.2.val = lane →
    (σ.Finished t ∨ (t.1.val/8 = k ∧ ∃ e, σ.Waiting t e)) →
    ∃ x, B.send j (row%8) (C.shardSlot j row s lane + 4*w) x
  sum : ∀ {j n r row lane w} {t : S.Thread}, C.rows[j]? = some n →
    r < 8 → row < n → lane < 896 → w < 4 → t.1.val = push j (row%8) → t.2.1.val % n = row →
    128*(t.2.1.val/n)+t.2.2.val = lane → σ.Finished t →
    ∃ x, B.send j r (C.sumSlot j row lane + 4*w) x

variable {σ} {k : Nat}

theorem Round.sent (ρ : σ.Round k) {B : σ.H.Slots} (sent : σ.Posted B k)
    (owner : l/8 = k) (hr : r < 8) (u : Route C j r b s a l) : ∃ x, B.send j r b x := by
  have n := u.active
  cases u with
  | shard row src lane word own eq =>
    subst b r
    obtain ⟨t,⟨idx,tx,ty⟩,-⟩ := σ.hc.push_thread n src row lane
    have here : t.1.val / 8 = k := by unfold push at idx owner; omega
    exact sent.shard n row lane src word idx tx ty ((ρ.peers t here).imp_right (And.intro here))
  | sum row lane word eq =>
    subst b
    obtain ⟨t,⟨idx,tx,ty⟩,-⟩ := σ.hc.push_thread n (Nat.mod_lt _ (by decide : 0 < 8)) row lane
    exact sent.sum n hr row lane word idx tx ty
      (ρ.prior t (by unfold push at idx; unfold norm at owner; omega))

end Stall
end Lachesis.AllReduce
