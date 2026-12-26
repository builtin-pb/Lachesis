import Kernels.TopkMask.Code
import Kernels.TopkMask.NoNaN
import Kernels.TopkMask.Radix

/-! # One mask computation on four words

The singleton and both members of a pair have the same four unrolled
comparisons. Each uses the original input bits and the same pivot.
No restriction on the chosen register values is needed.
-/

namespace Lachesis.TopkMask.Lane
open Flow

/-- The sign test and XOR in K788–790 recover the pivot key's preimage.
The low word is used even on a speculative read of a non-number. -/
theorem inverse (v : Nat) :
    AluOp.apply (.xor 32) [AluOp.apply .selp
      [2^32 - 1, 2^31, AluOp.apply (.setp .gt 32 true) [v,2^32 - 1]],v] =
    Radix.unkey (v % 2^32) := by
  have same : AluOp.apply (.setp .gt 32 true) [v,2^32 - 1] =
      AluOp.apply (.setp .gt 32 true) [v % 2^32,2^32 - 1] := by
    simp only [AluOp.apply,Cmp.on,toInt,Nat.mod_mod]
  rw [← Radix.invert_key (Nat.mod_lt v (by decide : 0 < 2^32)),same]
  simp only [AluOp.apply,Nat.xor_mod_two_pow,Nat.mod_mod]

namespace Four
variable {L Q T : Type} {e : Env Nat L} {P : Plan L Q T} {q : Q}
    {b : Regs} {n m pc d p i : Nat} {x : Nat → Nat}

private def compare := AluOp.fsetp ⟨true,false,false,true⟩ Float.f32 true 1

private theorem lines (site : pc = 659 ∧ d = 478 ∨ pc = 795 ∧ d = 576 ∨ pc = 806 ∧ d = 589)
    (hi : i < 4) :
    text.line (pc+2*i) = (none,.alu compare (d+4+2*i) [.reg (d+i),.reg 472]) ∧
    text.line (pc+2*i+1) = (none,.alu .selp (d+5+2*i)
      [.imm 0xff800000,.reg (d+i),.reg (d+4+2*i)]) := by
  rcases site with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> interval_cases i <;> exact ⟨rfl,rfl⟩

def results (b : Regs) (d p : Nat) (x : Nat → Nat) : Nat → Regs
  | 0 => b
  | i+1 => (d+5+2*i,mask (x i) p) :: (d+4+2*i,compare.apply [x i,p]) :: results b d p x i

private theorem earlier {a r y : Nat} (ha : a < r) :
    ((r,y)::b).lookup a = b.lookup a := by
  rw [List.lookup_cons,beq_eq_false_iff_ne.mpr (ne_of_lt ha)]

private theorem intact {a : Nat} (ha : a < d+4) :
    (results b d p x i).lookup a = b.lookup a := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [results, earlier (by omega), earlier (by omega), ih]

theorem go (h : OfText e text.line Site.length 0)
    (site : pc = 659 ∧ d = 478 ∨ pc = 795 ∧ d = 576 ∨ pc = 806 ∧ d = 589)
    (hp : b.lookup 472 = some p) (hx : ∀ i < 4, b.lookup (d+i) = some (x i))
    (cont : Go e (fun _ _ => True) P (fun _ => True) n (pc+8) m (results b d p x 4) q) :
    Go e (fun _ _ => True) P (fun _ => True) (n+8) pc m b q := by
  have run : ∀ left i, i + left = 4 →
      Go e (fun _ _ => True) P (fun _ => True) (n+2*left) (pc+2*i) m (results b d p x i) q := by
    intro left
    induction left with
    | zero =>
      intro i hi
      obtain rfl : i = 4 := by omega
      exact cont
    | succ left ih =>
      intro i hi
      have lt : i < 4 := by omega
      have hr : (results b d p x i).lookup (d+i) = some (x i) :=
        (intact (by omega)).trans (hx i lt)
      have hv : (results b d p x i).lookup 472 = some p := (intact (by omega)).trans hp
      let test := compare.apply [x i,p]
      rw [show n+2*(left+1) = n+2*left+1+1 by omega]
      refine Go.alu (ns := [x i,p]) (w := test) h (Nat.blt_eq.mpr (by unfold Site.length; omega))
        (lines site lt).1 (by simp [vals,opd,hr,hv]) rfl rfl rfl ?_
      have hs : ((d+4+2*i,test)::results b d p x i).lookup (d+i) = some (x i) :=
        (earlier (by omega)).trans hr
      refine Go.alu (ns := [0xff800000,x i,test]) (w := mask (x i) p)
        h (Nat.blt_eq.mpr (by unfold Site.length; omega)) (lines site lt).2
        (by simp [vals,opd,hs]) rfl rfl (mask_ltu _ _) ?_
      rw [show pc+2*i+1+1 = pc+2*(i+1) by omega]
      exact ih (i+1) (by omega)
  exact run 4 0 rfl

end Four
end Lachesis.TopkMask.Lane
#print axioms Lachesis.TopkMask.Lane.Four.go
#print axioms Lachesis.TopkMask.Lane.inverse
