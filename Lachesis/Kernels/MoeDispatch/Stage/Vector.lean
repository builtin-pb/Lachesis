import Kernels.MoeDispatch.Stage.Select

/-! # A copy of 16 bytes, from staging into the return area -/

namespace Lachesis.Dispatch.Stage
open Front Lachesis.Flow

variable {S : Launches} {C : Calls} {t : S.Thread}
    {x u a : Nat}

set_option maxRecDepth 10000 in
theorem locations (H : History S C) (hk : t.1.val/8%6 = 4)
    (staged : C.direct (t.1.val/48) (t.1.val%8) = false)
    (hx : x < 8*C.slots (t.1.val/48)) (hu : u < 224)
    (ha : a < 4) :
    let n := t.1.val/48
    let r := t.1.val%8
    let off := x*rowBytes + 16*u + 3584*a
    let sa := src C n r x + 16*u + 3584*a
    let da := dst C r x + 16*u + 3584*a
    sa < 2^64 ∧ da < 2^64 ∧
    (S.prog.env t).elems (.sp .global) 4 4 sa = some (heapVec t.1.val 8 off 4 4) ∧
    (S.prog.env t).elems (.sp .global) 4 4 da =
      some (heapVec t.1.val r (At.contributions C.capacity+off) 4 4) := by
  let n := t.1.val/48
  let r := t.1.val%8
  let w := C.buffer r r
  let s := C.tensor n r 5
  let off := x*rowBytes + 16*u + 3584*a
  have hn : n < C.count := H.contract.bound t.1
  have hr : r < 8 := Nat.mod_lt _ (by decide)
  have hm := (H.contract.valid.step n hn).2.1
  have hh : x < 8*C.slots n := hx
  have target := H.buffers_at t.1 hr
  have source := H.tensor_at t.1 (p := 5) (i := 0) (by rw [hk]; simp [Calls.tensors,staged])
  have hb : w+At.size C.capacity < 2^64 := target.bound
  have hs : s+8*C.slots n*rowBytes < 2^64 := source.bound
  have al : 128 ∣ w := H.contract.valid.buffer_aligned hr _
  have as' : 16 ∣ s := H.contract.valid.aligned n hn r hr 5 (by decide)
  have endS : off+16 ≤ 8*C.slots n*rowBytes := by
    unfold off rowBytes; omega
  have endD : At.contributions C.capacity+off+16 ≤ At.size C.capacity := by
    unfold At.size rowBytes; unfold rowBytes at endS; omega
  have sAddr : src C n r x + 16*u + 3584*a = s+off := by unfold src s off; omega
  have dAddr : dst C r x + 16*u + 3584*a = w+(At.contributions C.capacity+off) := by unfold dst w off; omega
  dsimp only
  rw [sAddr,dAddr]
  refine ⟨by omega,by omega,?_,?_⟩
  · exact H.elems_heap t (.inl rfl) source (k := 4) (u := 4) (o := off) (by decide)
      (by change (s+off)%16 = 0; unfold off rowBytes; omega) endS
  · exact H.elems_heap t (.inl rfl) target (k := 4) (u := 4) (o := At.contributions C.capacity+off) (by decide)
      (by change (w+(At.contributions C.capacity+off))%16 = 0
          unfold At.contributions At.align off rowBytes; omega) endD

end Lachesis.Dispatch.Stage
