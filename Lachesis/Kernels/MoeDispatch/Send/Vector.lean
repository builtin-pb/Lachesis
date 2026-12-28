import Kernels.MoeDispatch.Send.Stride
import Kernels.MoeDispatch.Send.Fields

/-! # Vector addresses within one row -/

namespace Lachesis.Dispatch.Send
open Front Lachesis.Flow

structure Inputs where
  lo : VectorRead
  hi : VectorRead

def Inputs.empty : Inputs := ⟨⟨.all,.all⟩,⟨.all,.all⟩⟩

def Inputs.atVec (x : Inputs) (k : Nat) := if k=0 then x.lo else x.hi

def Inputs.regs (x : Inputs) (u : Nat) : Regs :=
  [(243,x.lo.get 3),(242,x.lo.get 2),(241,x.lo.get 1),(240,x.lo.get 0)] ++
    if 223 < u then [] else
    [(247,x.hi.get 3),(246,x.hi.get 2),(245,x.hi.get 1),(244,x.hi.get 0)]

def rowBase (C : Calls) (j r z p : Nat) := C.tensor j r p + z*width p

def sourceRead (κ : Nat) (p z v : Nat) (d : VectorRead) :=
  readVec (heapVec κ (8+p) (z*width p+v) 4 4) .weak d.told

variable {S : Launches} {C : Calls} {t : S.Thread} {j r z p k u : Nat}

theorem sourceBound (H : History S C) (hk : t.1.val/8%6 = 1) (hj : t.1.val/48 = j)
    (hr : t.1.val%8 = r) (hz : z < C.rows j r) (hp : p < 4) :
    rowBase C j r z p + width p < 2^64 ∧ z * width p < 2^31 := by
  have g := input H t.1 hk hp
  rw [hj,hr] at g
  have cap := H.contract.valid.step j (hj ▸ H.contract.bound t.1)
  have lim := (cap.2.2.1 r (by omega)).trans (cap.2.1.trans H.contract.valid.room)
  have end_ : z*width p + width p ≤ C.rows j r * width p := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hz
  have bound := g.bound
  unfold rowBase
  constructor
  · omega
  rcases width_cases hp with eq|eq|eq <;> rw [eq] <;> omega

theorem sourceElems (H : History S C) (hk : t.1.val/8%6 = 1) (hj : t.1.val/48 = j)
    (hr : t.1.val%8 = r) (hz : z < C.rows j r) (hp : p < 4) (hv : Owns p u k) :
    (S.prog.env t).elems (.sp .global) 4 4 (C.tensor j r p + (z*width p+byteAt u k)) =
      some (heapVec t.1.val (8+p) (z*width p+byteAt u k) 4 4) := by
  have g := input H t.1 hk hp
  rw [hj,hr] at g
  have o : z * width p + width p ≤ C.rows j r * width p := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hz
  obtain ⟨lim,mod⟩ := hv.offset
  refine H.elems_heap t (.inl rfl) g (by decide) ?_ (by omega)
  have al := H.contract.valid.aligned j (hj ▸ H.contract.bound t.1) r (by omega) p (by omega)
  have : 32 ∣ z * width p := dvd_mul_of_dvd_right (width_block hp) _
  omega

end Lachesis.Dispatch.Send
#print axioms Lachesis.Dispatch.Send.sourceElems
