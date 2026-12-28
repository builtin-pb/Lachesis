import Kernels.FA4SplitContext.Spec
import Proofs.Kit.Lines

/-! # Shared transpose, four-deep ring and global addresses of combine

A thread t writes the split t/8 for row t%8. The reader is lane t/8 of
warp t%8. Reuse as weights preserves the swizzle. The vector ring is
private to one lane even before any guard on the data is known.
-/

namespace Lachesis.FA4SplitContext

namespace Combine

/-- Shared word offset made at C209–210. -/
def slot (t : Nat) := t / 32 ^^^ t

theorem slot_lt {t : Nat} (h : t < 256) : slot t < 256 :=
  Nat.xor_lt_two_pow (n := 8) (by omega) h

theorem slot_inv {t : Nat} (h : t < 256) : slot (slot t) = t := by
  have hi : slot t / 32 = t / 32 := by
    unfold slot
    rw [show 32 = 2^5 by decide, Nat.xor_div_two_pow, show t / 2^5 / 2^5 = 0 by omega, Nat.zero_xor]
  rw [slot, hi, slot, Nat.xor_xor_cancel_left]

theorem slot_inj {s t : Nat} (hs : s < 256) (ht : t < 256) (eq : slot s = slot t) :
    s = t := by
  rw [← slot_inv hs, ← slot_inv ht, eq]

/-- C296–302 address the source thread with the same permutation that
C207–212 used, down to the shift of r124 (before the warp is inserted). -/
theorem transpose : ∀ l < 32, ∀ w < 8,
    let t := 8*l+w
    let r124 := (AluOp.shl 32).apply [l,3]
    let r125 := (AluOp.or 32).apply [r124,w]
    let r126 := (AluOp.shr 32 false).apply [r124,5]
    let r127 := (AluOp.xor 32).apply [r126,r125]
    t < 256 ∧ t/8 = l ∧ t%8 = w ∧ r127 = slot t := by
  decide +kernel

/-- The whole weight-address computation at C402–409 and C566–573,
including the carry to the second 64-word slab at k=8. -/
theorem weight_slot : ∀ k < 9, ∀ w < 8,
    let lo := (AluOp.shl 32).apply [k%8,3]
    let hi := (AluOp.shl 32).apply [k/8,6]
    let a := (AluOp.add 32).apply [(AluOp.or 32).apply [lo,w], hi]
    let b := (AluOp.and 32).apply [(AluOp.shr 32 false).apply [a,5],31]
    (AluOp.shl 32).apply [(AluOp.xor 32).apply [b,a],2] = 4 * slot (8*k+w) := by
  decide +kernel

theorem cursor (k : Nat) :
    (if k%8+1 = 8 then 0 else k%8+1) = (k+1)%8 ∧
    k/8 + (if k%8+1 = 8 then 1 else 0) = (k+1)/8 := by
  split <;> omega

/-- C235–243 form an offset 16t by interleaving a warp and a lane, and
four columns per lane. -/
theorem lane_fields : ∀ t < 256,
    let w := (AluOp.shr 32 false).apply [t,5]
    let l := (AluOp.and 32).apply [t,31]
    let col := (AluOp.and 32).apply [(AluOp.shl 32).apply [t,2],124]
    let lo := (AluOp.and 32).apply [(AluOp.shl 32).apply [t,4],496]
    let hi := (AluOp.shl 32).apply [w,9]
    w = t/32 ∧ l = t%32 ∧ col = 4*(t%32) ∧ (AluOp.or 32).apply [hi,lo] = 16*t := by
  decide +kernel

/-- C244,281,291 and each unrolled copy. The thread number includes the warp. -/
def ring (s t : Nat) := 1152 + 4096*(s%4) + 16*t

theorem ring_bounds {t : Nat} (ht : t < 256) (s : Nat) :
    1152 ≤ ring s t ∧ ring s t + 16 ≤ 17536 ∧ ring s t % 16 = 0 := by
  unfold ring
  omega

theorem ring_same {t t' s s' j j' : Nat} (ht : t < 256) (ht' : t' < 256)
    (hj : j < 16) (hj' : j' < 16) (eq : ring s t + j = ring s' t' + j') :
    t = t' ∧ s%4 = s'%4 ∧ j = j' := by
  unfold ring at eq
  omega

/-- After the wait for k, any other fill in that thread for an overlapping
byte is either older or issued strictly after iteration k's read. -/
theorem ring_conflict {t t' k s j j' : Nat} (ht : t < 256) (ht' : t' < 256)
    (hj : j < 16) (hj' : j' < 16) (eq : ring k t + j = ring s t' + j')
    (hne : s ≠ k) : t = t' ∧ (s + 4 ≤ k ∨ k < s - 3) := by
  obtain ⟨et,es,_⟩ := ring_same ht ht' hj hj' eq
  omega

/-- C395,412,451,488,525 and the corresponding loads use fixed offsets.
The scalar remainder of at most three visits cannot issue a prefetch. -/
theorem unroll {n k : Nat} (hn : n ≤ 9) (hk : k < n) :
    ((AluOp.and 32).apply [n,0xfffffffc] = 4*(n/4)) ∧
    ((AluOp.and 32).apply [n,3] = n%4) ∧
    (k < 4*(n/4) → k-k%4+4 ≤ 4*(n/4)) ∧
    (4*(n/4) ≤ k → k%4 = k-4*(n/4) ∧ n ≤ k+3) := by
  have bits : ∀ v ≤ 9,
      (AluOp.and 32).apply [v,0xfffffffc] = 4*(v/4) ∧
      (AluOp.and 32).apply [v,3] = v%4 := by decide +kernel
  exact ⟨(bits n hn).1, (bits n hn).2, by omega, by omega⟩

end Combine

namespace Call
variable {c : Call} {r h e s r' h' e' s' : Nat}

theorem vector_inj (hr : r < c.queries) (hh : h < 16) (he : e < 128)
    (hr' : r' < c.queries) (hh' : h' < 16) (he' : e' < 128)
    (eq : c.vector r h e s = c.vector r' h' e' s') :
    r = r' ∧ h = h' ∧ e = e' ∧ s = s' := by
  unfold vector at eq
  obtain ⟨a,E⟩ := divmod_eq he he' eq
  obtain ⟨b,H⟩ := divmod_eq hh hh' a
  obtain ⟨S,R⟩ := divmod_eq hr hr' b
  exact ⟨R,H,E,S⟩

theorem logIndex_inj (hr : r < c.queries) (hh : h < 16)
    (hr' : r' < c.queries) (hh' : h' < 16)
    (eq : c.logIndex r h s = c.logIndex r' h' s') :
    r = r' ∧ h = h' ∧ s = s' := by
  unfold logIndex at eq
  obtain ⟨a,R⟩ := divmod_eq hr hr' eq
  rw [Nat.mul_comm 16 s, Nat.mul_comm 16 s'] at a
  obtain ⟨S,H⟩ := divmod_eq hh hh' a
  exact ⟨R,H,S⟩

set_option maxRecDepth 16384 in
theorem vector_bound (hr : r < c.queries) (hh : h < 16) (he : e < 128) (hs : s < c.splits) :
    4 * c.vector r h e s + 4 ≤ c.bytes .part := by
  have m := Nat.mul_le_mul_right c.queries (show s+1 ≤ c.splits from hs)
  rw [Nat.succ_mul] at m
  change 4 * c.vector r h e s + 4 ≤ 8192 * c.queries * c.splits
  unfold vector
  rw [Nat.mul_assoc 8192, Nat.mul_comm c.queries c.splits]
  omega

set_option maxRecDepth 16384 in
theorem logIndex_bound (hr : r < c.queries) (hh : h < 16) (hs : s < c.splits) :
    4 * c.logIndex r h s + 4 ≤ c.bytes .logs := by
  have m := Nat.mul_le_mul_right c.queries (show 16*s+h+1 ≤ 16*c.splits by omega)
  rw [Nat.succ_mul, Nat.mul_assoc 16] at m
  change 4 * c.logIndex r h s + 4 ≤ 64 * c.queries * c.splits
  unfold logIndex
  rw [Nat.mul_assoc 64, Nat.mul_comm c.queries c.splits]
  omega

end Call
end Lachesis.FA4SplitContext
