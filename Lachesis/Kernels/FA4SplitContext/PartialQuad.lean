import Kernels.FA4SplitContext.PartialOp

/-! # From the two cvt.rn.bf16x2 instructions to a tensor row's two cells -/

namespace Lachesis.FA4SplitContext.Partial.Read
open Front Flow
open FA4Causal (Half)
open FA4Causal.V (quadE cvt2 quad_ halfOf cellOf Has)

def probPC (pc i : Nat) := pc+i+24*(i/32)
def cvtPC (pc j : Nat) := pc+32+3*j+32*(j/8)
noncomputable def P (pc i : Nat) := dst (probPC pc i)
noncomputable def quad (pc j : Nat) := dst (cvtPC pc j + 2)

noncomputable def quads (pc : Nat) :=
  (List.range 16).all fun j =>
    let p := cvtPC pc j
    atPC p (.alu cvt2 (dst p) [.reg (P pc (4*j+3)),.reg (P pc (4*j+2))]) &&
    atPC (p+1) (.alu cvt2 (dst (p+1)) [.reg (P pc (4*j+1)),.reg (P pc (4*j))]) &&
    atPC (p+2) (.alu (.pack 32) (dst (p+2)) [.reg (dst (p+1)),.reg (dst p)])

variable {pc : Nat} {f : Nat → Nat}

theorem round (facts : Facts f pc 112) (sites : quads pc)
    {i : Nat} (hi : i < 64) :
    Half (f (P pc i)) (halfOf (cellOf fun j => f (quad pc j)) i) := by
  let j := i/4
  have hj : j < 16 := by unfold j; omega
  have h := List.all_eq_true.mp sites j (List.mem_range.mpr hj)
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨upper,lower⟩,pack⟩ := h
  have lo : pc ≤ cvtPC pc j := by unfold cvtPC; omega
  have up : cvtPC pc j+2 < pc+112 := by unfold cvtPC; omega
  have made : Has f (quadE (P pc (4*j)) (P pc (4*j+1)) (P pc (4*j+2)) (P pc (4*j+3)))
      (f (quad pc j)) :=
    ⟨f (dst (cvtPC pc j+1)),f (dst (cvtPC pc j)),
      ⟨_,_,rfl,rfl,facts.atPC _ (by omega) (by omega) lower⟩,
      ⟨_,_,rfl,rfl,facts.atPC _ (by omega) (by omega) upper⟩,
      facts.atPC _ (by omega) (by omega) pack⟩
  obtain ⟨a,b,c,d⟩ := quad_ made
  obtain ⟨h0,h1,h2,h3⟩ :
      (i%4=0 → i=4*j) ∧ (i%4=1 → i=4*j+1) ∧
      (i%4=2 → i=4*j+2) ∧ (i%4=3 → i=4*j+3) := by unfold j; omega
  unfold halfOf cellOf
  rw [show i/2/2 = j by unfold j; omega]
  rcases (by omega : i%4=0 ∨ i%4=1 ∨ i%4=2 ∨ i%4=3) with h|h|h|h
  · rw [show i/2%2 = 0 by omega,show i%2 = 0 by omega,h0 h]; exact a
  · rw [show i/2%2 = 0 by omega,show i%2 = 1 by omega,h1 h]; exact b
  · rw [show i/2%2 = 1 by omega,show i%2 = 0 by omega,h2 h]; exact c
  rw [show i/2%2 = 1 by omega,show i%2 = 1 by omega,h3 h]
  exact d

end Lachesis.FA4SplitContext.Partial.Read
