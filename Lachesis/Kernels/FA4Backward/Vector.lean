import Kernels.FA4Backward.Entry
import Kernels.FA4Backward.Layout

/-! # The heap pointers used by the scalar and vector instructions

Name each element by the bytes of the first allocation table. The model
checks alignment once for the whole vector, including the two 64-bit
registers of an accumulator load. -/

namespace Lachesis.Backward.Setup
open Front

variable {S : Launches} (D : Setup S) (t : S.Thread)
  {x : Buffer} {a n w : Nat} {win : Win}

def localBytes (a w : Nat) : List Place :=
  ((bytesAt D.A.ℓ a w).getD []).map (some t.1.val, ·)

def vector (a w n : Nat) := (List.range n).map fun i => D.localBytes t (a+i*w) w

/-- Include the end of the transfer in the bound on untruncated address
arithmetic. The address itself may include both batch and head strides. -/
structure Access (x : Buffer) (a n : Nat) : Prop where
  lo : D.c.base x ≤ a
  hi : a+n ≤ D.c.base x + D.c.bytes x
  align : a % n = 0
  pos : 0 < n

variable {D}

theorem Access.last (h : D.Access x a n) : a+n < 2^64 :=
  lt_of_le_of_lt h.hi (Layout.end_lt ((D.adm.2.1 D.A (by rw [D.ls]; simp)).2.1) D.inv.memory x)

theorem Access.lt (h : D.Access x a n) : a < 2^64 := by
  have := h.last
  omega

theorem Access.bytes (h : D.Access x a n)
    (hw : win = .sp .global ∨ win = .generic) :
    ∃ ls, bytesAt D.A.ℓ a n = some ls ∧ D.localBytes t a n = ls.map (some t.1.val, ·) ∧
      (S.prog.env t).bytes win n n a = some (D.localBytes t a n) := by
  have eq : D.c.base x + (a-D.c.base x) = a := Nat.add_sub_of_le h.lo
  obtain ⟨_,ls,hb,he⟩ := D.inv.buffer_bytes D.ls D.adm (x:=x) (o:=a-D.c.base x) h.pos
    (by have := h.hi; omega)
  rw [eq] at hb he
  simp only [localBytes,hb,Option.getD_some]
  exact ⟨ls,rfl,rfl,he t win hw n h.align⟩

theorem Access.part (h : D.Access x a (w*n)) {i : Nat} (hi : i < n) :
    D.Access x (a+i*w) w := by
  have hw := Nat.pos_of_mul_pos_right h.pos
  have h' := Nat.mul_le_mul_right w hi
  rw [Nat.succ_mul,Nat.mul_comm n] at h'
  refine ⟨h.lo.trans (Nat.le_add_right _ _),by have := h.hi; omega,?_,hw⟩
  apply Nat.mod_eq_zero_of_dvd
  exact Nat.dvd_add (dvd_trans (dvd_mul_right w n) (Nat.dvd_of_mod_eq_zero h.align))
    (dvd_mul_left w i)

theorem Access.elems (h : D.Access x a (w*n))
    (hw : win = .sp .global ∨ win = .generic) :
    (S.prog.env t).elems win w n a = some (D.vector t a w n) := by
  obtain ⟨_,_,_,he⟩ := h.bytes t hw
  simp only [Env.bytes] at he
  cases hc : (S.prog.env t).locate win (w*n) a with
  | none => simp [hc] at he
  | some l =>
    simp only [Env.elems,hc,Option.isSome_some,guard,↓reduceIte,Option.bind_eq_bind,
      Option.pure_def,Option.bind_some,vector]
    apply mapM_some
    intro i hi
    obtain ⟨_,_,_,hs⟩ := (h.part (List.mem_range.mp hi)).bytes t hw
    cases hz : (S.prog.env t).locate win w (a+i*w) <;> simp [Env.bytes,hz] at hs
    exact hs

end Lachesis.Backward.Setup
#print axioms Lachesis.Backward.Setup.Access.elems
