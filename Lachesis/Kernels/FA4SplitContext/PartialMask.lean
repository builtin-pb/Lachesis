import Kernels.FA4SplitContext.PartialOp

/-! # Masking the last key block by two right-shifted words of ones -/

namespace Lachesis.FA4SplitContext.Partial.Read
open Front Flow
open FA4Causal (negInf)
open FA4Causal.V (maskE mask_ Has)

def testPC (p i : Nat) := p + 3*i + 2*(i/32) + if i%32 = 31 then 0 else 1
noncomputable def masked (p i : Nat) := dst (testPC p i+1)

noncomputable def bitOps (p b x r : Nat) : Bool :=
  let q := dst p
  let y := dst (p+1)
  if b = 31 then
    atPC p (.alu (.setp .gt 32 true) q [.reg r,.imm 4294967295]) &&
    atPC (p+1) (.alu .selp y [.imm negInf,.reg x,.reg q])
  else
    atPC (p-1) (.alu (.and 32) (dst (p-1)) [.reg r,.imm (2^b)]) &&
    if b = 0 then
      atPC p (.alu (.setp .ne 32 false) q [.reg (dst (p-1)),.imm 0]) &&
      atPC (p+1) (.alu .selp y [.reg x,.imm negInf,.reg q])
    else
      atPC p (.alu (.setp .eq 32 false) q [.reg (dst (p-1)),.imm 0]) &&
      atPC (p+1) (.alu .selp y [.imm negInf,.reg x,.reg q])

variable {f X W : Nat → Nat} {lo len p b x r z : Nat}

theorem bit (facts : Facts f lo len) (sites : bitOps p b x r)
    (edge : lo < p ∨ lo = p ∧ b=31) (upper : p+1 < lo+len) :
    Has f (maskE x r b) (f (dst (p+1))) := by
  unfold bitOps at sites
  dsimp only at sites
  unfold maskE
  by_cases top : b=31
  · rw [if_pos top] at sites
    obtain ⟨a,c⟩ := (Bool.and_eq_true _ _).mp sites
    rw [if_neg (by omega),if_pos top]
    exact ⟨_,_,f (dst p),rfl,rfl,⟨_,_,rfl,rfl,facts.atPC _ (by omega) (by omega) a⟩,
      facts.atPC _ (by omega) (by omega) c⟩
  rw [if_neg top] at sites
  obtain ⟨a,j⟩ := (Bool.and_eq_true _ _).mp sites
  by_cases zero : b=0
  · rw [if_pos zero] at j ⊢
    obtain ⟨q,v⟩ := (Bool.and_eq_true _ _).mp j
    subst b
    exact ⟨_,_,f (dst p),rfl,rfl,
      ⟨f (dst (p-1)),_,⟨_,_,rfl,rfl,facts.atPC _ (by omega) (by omega) a⟩,rfl,
        facts.atPC _ (by omega) (by omega) q⟩,facts.atPC _ (by omega) (by omega) v⟩
  rw [if_neg zero] at j ⊢
  rw [if_neg top]
  obtain ⟨q,v⟩ := (Bool.and_eq_true _ _).mp j
  exact ⟨_,_,f (dst p),rfl,rfl,
    ⟨f (dst (p-1)),_,⟨_,_,rfl,rfl,facts.atPC _ (by omega) (by omega) a⟩,rfl,
      facts.atPC _ (by omega) (by omega) q⟩,facts.atPC _ (by omega) (by omega) v⟩

noncomputable def masks (p : Nat) (X W : Nat → Nat) :=
  (List.range 64).all fun i => bitOps (testPC p i) (i%32) (X i) (W (i/32))

theorem masks_applied (facts : Facts f p 193) (sites : masks p X W)
    (ok : ∀ k < 2, f (W k) < 2^32 ∧ ∀ b < 32,
      (f (W k)).testBit b = decide (32*k + b < z)) :
    ∀ i < 64, f (masked p i) = if i < z then f (X i) else negInf := by
  intro i hi
  obtain ⟨fit,eq⟩ := ok (i/32) (by omega)
  have test := List.all_eq_true.mp sites i (List.mem_range.mpr hi)
  have calculation := bit facts test (by unfold testPC; split <;> omega)
    (by unfold testPC; split <;> omega)
  rw [masked,mask_ (by omega) fit calculation,eq _ (by omega),show 32*(i/32)+i%32=i by omega]
  simp

end Lachesis.FA4SplitContext.Partial.Read
