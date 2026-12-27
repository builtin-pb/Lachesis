import Kernels.MoeDispatch.Launch.Address

/-! # One combine block's input and output ranges

The block index selects a token within the final tensor. For each live
source, the row in a peer's return area uses the caller's stride and the
same ticket as dispatch. -/

namespace Lachesis.Dispatch.Combine
open Front

/-- The sources, in the order written by the first warp. -/
structure Rows where
  count : Nat
  peer : Nat → Nat
  slot : Nat → Nat

structure Rows.Valid (d : Rows) (m : Nat) : Prop where
  size : d.count ≤ 8
  bounds : ∀ k < d.count, d.peer k < 8 ∧ d.slot k < m

variable {S : Launches} {C : Calls} {j r x a k : Nat}

def row (C : Calls) (j r : Nat) (d : Rows) (k : Nat) : Nat :=
  At.contributions C.capacity + returnRow C j r (d.slot k)

def pointer (C : Calls) (j r : Nat) (d : Rows) (k : Nat) : Nat :=
  C.buffer r (d.peer k) + row C j r d k

def output (C : Calls) (j r x : Nat) : Nat :=
  C.tensor j r 6 + x * rowBytes

theorem row_aligned (C : Calls) (j r : Nat) (d : Rows) (k : Nat) :
    row C j r d k % 16 = 0 := by
  unfold row At.contributions At.align returnRow rowBytes
  omega

theorem row_fits (C : Calls) {d : Rows} (hr : r < 8) (hm : C.slots j ≤ C.capacity)
    (hk : d.slot k < C.slots j) :
    row C j r d k + rowBytes ≤ At.size C.capacity := by
  have ht := Nat.mul_le_mul_right (C.slots j) hr
  rw [Nat.succ_mul] at ht
  unfold row At.size returnRow rowBytes
  omega

theorem pointer_def (C : Calls) (j r : Nat) (d : Rows) (k : Nat) :
    pointer C j r d k =
      d.slot k * rowBytes + (C.buffer r (d.peer k) + At.contributions C.capacity +
        r*C.slots j*rowBytes) := by
  unfold pointer row returnRow
  rw [Nat.add_mul]; omega

variable (H : History S C) (t : S.Thread)
include H

theorem read_address {d : Rows} (hr : t.1.val%8 = r) (hj : t.1.val/48 = j)
    (hd : d.Valid (C.slots j)) (hk : k < d.count) (ha : a < 896) :
    pointer C j r d k + 16*a < 2^64 ∧
    (S.prog.env t).elems .generic 4 4 (pointer C j r d k + 16*a) =
      some (heapVec t.1.val (d.peer k) (row C j r d k + 16*a) 4 4) := by
  subst j r
  have hq := hd.bounds k hk
  have reg := H.buffers_at t.1 hq.1
  have bound := reg.bound
  have al := H.contract.valid.buffer_aligned (Nat.mod_lt t.1.val (by decide)) (d.peer k)
  have ax := row_aligned C (t.1.val/48) (t.1.val%8) d k
  have lim := row_fits (d:=d) (k:=k) C (Nat.mod_lt t.1.val (by decide))
    (H.contract.valid.step _ (H.contract.bound t.1)).2.1 hq.2
  unfold rowBytes at lim
  unfold pointer
  rw [Nat.add_assoc]
  exact ⟨by omega,H.elems_heap t (.inr rfl) reg (by decide) (by omega) (by omega)⟩

set_option maxRecDepth 6000 in
theorem write_address (hc : t.1.val/8%6 = 5) (hr : t.1.val%8 = r) (hj : t.1.val/48 = j)
    (hx : x < C.rows j r) (ha : a < 896) :
    output C j r x + 16*a < 2^64 ∧
    (S.prog.env t).elems (.sp .global) 4 4 (output C j r x + 16*a) =
      some (heapVec t.1.val 8 (x*rowBytes + 16*a) 4 4) := by
  subst j r
  have reg := H.tensor_at t.1 (i:=0) (p:=6) (by rw [hc]; rfl)
  have bound := reg.bound
  have al := H.contract.valid.aligned _ (H.contract.bound t.1) _ (Nat.mod_lt t.1.val (by decide)) 6 (by decide)
  let r := t.1.val%8
  let j := t.1.val/48
  change C.tensor j r 6 + C.rows j r * 14336 < 2^64 at bound
  have within : x*rowBytes + 16*a + 16 ≤ C.rows j r * 14336 := by
    change x < C.rows j r at hx
    unfold rowBytes; omega
  have aligned : (C.tensor j r 6 + (x*rowBytes + 16*a)) % 16 = 0 := by
    change 16 ∣ C.tensor j r 6 at al
    unfold rowBytes; omega
  unfold output
  rw [Nat.add_assoc]
  refine ⟨?_,H.elems_heap t (.inl rfl) reg (by decide) aligned within⟩
  change C.tensor j r 6 + (x*rowBytes + 16*a) < 2^64
  omega

end Lachesis.Dispatch.Combine
