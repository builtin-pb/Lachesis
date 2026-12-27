import Kernels.AllReduce.Entry
import Proofs.Kit.Flow.Arith

/-! # The norm's grid wait and the branch to the rewrite

Every thread reaches the wait. The comparison after it is the linear index of the block times its size against the negative of the thread index. Only the first thread of the first block can fall through. -/

namespace Lachesis.AllReduce.Norm
open Front Lachesis.Flow

def atGrid (n x u a d s q z : Nat) : Regs :=
  [(3,0),(4,0),(5,n),(6,1),(7,1),(8,1),(9,0),(10,0),(11,1),(12,262144),
    (13,x),(14,896),(15,u),(29,a),(31,d),
    (35,AluOp.apply (.pack 32) [q,z]),(36,AluOp.apply (.pack 32) [d,s])]

def atCount (n a d s q z : Nat) : Regs :=
  [(11,1),(12,262144),(29,a),(31,d),
    (35,AluOp.apply (.pack 32) [q,z]),(36,AluOp.apply (.pack 32) [d,s]),(411,n)]

private theorem first (x u : Nat) (hx : x < 2048) (hu : u < 896) :
    AluOp.apply (.setp .ne 64 false) [x*896, AluOp.apply (.neg 64) [u]] =
      ind (¬(x = 0 ∧ u = 0)) := by
  rw [a_ne]
  change ind (¬ x*896 % 2^64 = ofInt 64 (-(u:Int)) % 2^64) = _
  rw [Nat.mod_eq_of_lt (by omega : x*896 < 2^64)]
  unfold ind ofInt
  by_cases zero : u = 0
  · subst u
    exact if_congr (by omega) rfl rfl
  have neg : (-(u:Int) % 2^64).toNat = 2^64-u := by omega
  exact if_congr (by rw [neg,Nat.mod_eq_of_lt (by omega : 2^64-u < 2^64)]; omega) rfl rfl

set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

theorem to_count {e : Env Reg Location} {good : Record → Prop} {T : Track e good}
    {n x u a d s q z i j m : Nat} {rs : Actions}
    (h : OfText e normText.line Site.normEnd 0)
    (hn : n ≤ 2048) (hx : x < 2048) (hu : u < 896)
    (p : T.Walk i j Site.normGrid m (atGrid n x u a d s q z) rs) :
    T.Walk i (j+25) (if x = 0 ∧ u = 0 then 397 else 421) m (atCount n a d s q z)
      (rs ++ [(j,⟨[[.asyncWait .grid]],[]⟩)]) := by
  have p := p.one (out := ⟨[[.asyncWait .grid]],[]⟩) h rfl rfl (fun _ _ => rfl)
  have p := p.alu (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [n]) (w := n) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [1]) (w := 1) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [0,1]) (w := 0) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [n]) (w := n) h rfl rfl rfl rfl rfl (by rw [a_cvt]; omega)
  have p := p.alu (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [x]) (w := x) h rfl rfl rfl rfl rfl (by rw [a_cvt]; omega)
  have p := p.alu (ns := [0,0]) (w := 0) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [0,n,x]) (w := x) h rfl rfl rfl rfl rfl
    (by rw [a_mad,Nat.zero_mul,Nat.zero_add]; omega)
  have p := p.alu (ns := [1]) (w := 1) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [896,1]) (w := 896) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [1]) (w := 1) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [896,1]) (w := 896) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [x,896]) (w := x*896) h rfl rfl rfl rfl rfl
    (by rw [a_mul]; omega)
  have p := p.alu (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [0,1,0]) (w := 0) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [0,896,u]) (w := u) h rfl rfl rfl rfl rfl (by rw [a_mad]; omega)
  have p := p.alu (ns := [u]) (w := u) h rfl rfl rfl rfl rfl (by rw [a_cvt]; omega)
  have p := p.alu (ns := [u]) (w := AluOp.apply (.neg 64) [u]) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [x*896,AluOp.apply (.neg 64) [u]]) (w := ind (¬(x=0 ∧ u=0)))
    h rfl rfl rfl rfl rfl (first x u hx hu)
  have p := p.alu (ns := [n,1]) (w := n) h rfl rfl rfl rfl rfl (by rw [a_mul]; omega)
  have p := p.branch (w := ind (¬(x=0 ∧ u=0))) h rfl rfl rfl
  rw [if_congr (ind_eq.trans not_not) rfl rfl] at p
  exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)

end Lachesis.AllReduce.Norm
