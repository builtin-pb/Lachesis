import Proofs.Snapshot.Shared.Project.Series

/-!
# The slot and parity of a cyclic buffer

The unbounded ordinal is a specification variable. The code keeps
the remainder and a bit only, possibly complemented by the producer.
-/
namespace Lachesis.Project.Rotation

def bit (flip : Bool) (q : Nat) := if flip then 1 - q%2 else q%2

def lap (d : Nat) (flip : Bool) (i : Nat) := bit flip (i/d)

def inc (s : Nat) := AluOp.apply (.add 32) [s,1]
def wrap (d s : Nat) := AluOp.apply (.setp .eq 32 false) [inc s,d]
def index (d s : Nat) := AluOp.apply .selp [0,inc s,wrap d s]
def toggle (d s p : Nat) :=
  AluOp.apply (.xor 32) [p,AluOp.apply .selp [1,0,wrap d s]]

theorem advance {d : Nat} (pos : 0 < d) (small : d < 2^32)
    (flip : Bool) (i : Nat) :
    index d (i%d) = (i+1)%d ∧ toggle d (i%d) (lap d flip i) = lap d flip (i+1) := by
  have h := Nat.mod_lt i pos
  have sum : i+1 = i%d+1+d*(i/d) := by have := Nat.mod_add_div i d; omega
  have add : inc (i%d) = i%d+1 := Nat.mod_eq_of_lt (by omega)
  unfold lap
  rw [sum,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ pos]
  unfold index toggle
  rcases (show i%d + 1 ≤ d by omega).eq_or_lt with eq | lt
  · have last : wrap d (i%d) = 1 := by
      rw [wrap,add,eq]
      simp [AluOp.apply,Cmp.on,Cmp.test]
    rw [last,add,eq,Nat.div_self pos,Nat.mod_self]
    refine ⟨rfl,?_⟩
    unfold bit
    have : i/d%2 = 0 ∨ i/d%2 = 1 := by omega
    rcases this with z|z
    · rw [z,show (1+i/d)%2 = 1 by omega]
      cases flip <;> rfl
    · rw [z,show (1+i/d)%2 = 0 by omega]
      cases flip <;> rfl
  · have stay : wrap d (i%d) = 0 := by
      rw [wrap,add]
      simp [AluOp.apply,Cmp.on,Cmp.test]
      omega
    rw [stay,add,Nat.mod_eq_of_lt lt,Nat.div_eq_of_lt lt,Nat.zero_add]
    refine ⟨rfl,?_⟩
    have : bit flip (i/d) = 0 ∨ bit flip (i/d) = 1 := by unfold bit; split <;> omega
    rcases this with h|h <;> rw [h] <;> rfl

end Lachesis.Project.Rotation
