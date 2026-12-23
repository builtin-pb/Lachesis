import Proofs.Snapshot.Fp8Gemm.Scheduler.Normalize
import Proofs.Snapshot.Fp8Gemm.Route

/-! # All operands of the scheduling warp are legal

The host geometry and the two slot cursors discharge every memory
check. The response belongs to the witness and can take any value.
-/

namespace Lachesis.Gemm.Scheduler

open Front Project

variable {ℓ : KLaunch} {a b c u t : Nat} (h : Host ℓ program a b c)
    (root : ℓ.clusters.rank u = 0)

include h root

theorem localWord (n : Nat) {tag : Nat} (small : tag < 512) (al : tag % 8 = 0) :
    (ℓ.env program u t).mbar (.sp .shared) (localAt tag n) = some (bytes u (word tag n) 8) := by
  have k := h.barrier (u := u) (t := t) (off := word tag n) layout .here
    (by unfold word slot; omega) (by unfold word; omega)
  rwa [root] at k

theorem inbox (n : Nat) :
    (ℓ.env program u t).elems (.sp .shared) 16 1 (base 0 (payload n)) =
      some [bytes u (payload n) 16] := by
  have k := h.scalar (u := u) (t := t) (k := 16) (off := payload n) layout .here
    (by unfold payload slot; omega) (by decide) (by unfold payload; omega)
  rwa [root] at k

theorem legal_end (n : Nat) :
    (trailing n).All (Request.Legal (ℓ.env program u t)) := by
  exact ⟨⟨_,localWord h root n (by decide) (by decide)⟩,
    ⟨_,localWord h root (n+1) (by decide) (by decide)⟩,trivial⟩

theorem legal (l n raw : Nat) :
    (request (duty l) l n raw (raw.testBit 64)).All
      (Request.Legal (ℓ.env program u t)) := by
  let e := ℓ.env program u t
  have pay {j tag : Nat} (hj : j < 4) (small : tag < 512) (al : tag % 8 = 0) (tx : Nat) :
      Request.Legal e (arrive (base j (word tag n)) tx) :=
    ⟨⟨_,h.barrier layout (.there j hj) (by unfold word slot; omega) (by unfold word; omega)⟩,
      ⟨⟨1,by decide⟩,rfl⟩⟩
  have peer {j tag : Nat} (hj : j < 4) (small : tag < 512) :
      e.mapa (localAt tag n) j = some (base j (word tag n)) :=
    h.mapa (by decide) hj (by unfold word slot; omega)
  have ack (k : Nat) : (acknowledge n k).All (Request.Legal e) :=
    ⟨trivial,trivial,peer (by decide) (by decide),pay (by decide) (by decide) (by decide) _,trivial⟩
  have ready (k : Nat) : (receive n raw (raw.testBit 64) k).All (Request.Legal e) := by
    unfold receive
    refine ⟨⟨_,localWord h root n (by decide) (by decide)⟩,⟨_,inbox h root n⟩,rfl,?_⟩
    split
    · rename_i yes
      exact ⟨yes,yes,yes,ack _⟩
    exact ack _
  unfold request
  refine ⟨⟨_,localWord h root n (by decide) (by decide)⟩,
    peer (by decide) (by decide),pay (by decide) (by decide) (by decide) _,
    ⟨_,localWord h root n (by decide) (by decide)⟩,trivial,?_⟩
  split
  · rename_i sending
    refine ⟨peer (armed sending) (by decide),pay (armed sending) (by decide) (by decide) _,?_⟩
    split
    · exact ⟨trivial,(h.cancel layout root (by unfold payload slot; omega)
        (by unfold payload; omega) (by unfold word slot; omega) (by unfold word; omega)).1,ready _⟩
    exact ready _
  exact ready _

end Lachesis.Gemm.Scheduler
