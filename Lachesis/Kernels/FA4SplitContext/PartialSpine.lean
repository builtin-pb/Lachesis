import Kernels.FA4SplitContext.PartialOp
import Kernels.FA4SplitContext.PartialStrands

/-! # Instruction sites of the two copies of the packed sum

The second copy starts with a scalar multiply and a packed add in
place of the first pair's pack. From the second pair onward the
schedule is the same. -/

namespace Lachesis.FA4SplitContext.Partial.Read
open Front Flow
open FA4Causal (G)
open FA4Causal.V (add2)

def lane (pc j k : Nat) :=
  if j = 0 then pc+k else pc+(5+8*(j-1)+2*k)

noncomputable def pairAt (p a b : Nat) :=
  atPC p (.alu (.pack 32) (dst p) [.reg a,.reg b])

noncomputable def addAt (p a b : Nat) :=
  atPC p (.alu add2 (dst p) [.reg a,.reg b])

noncomputable def spine (pc : Nat) (P : Nat → Nat) (x y : Nat) :=
  ((List.range 7).all fun j => (List.range 4).all fun k =>
    let i := 8*(j+1)+2*k
    let p := pc+(4+8*j+2*k)
    pairAt p (P i) (P (i+1)) && addAt (p+1) (dst (lane pc j k)) (dst p)) &&
  addAt (pc+60) (dst (lane pc 7 0)) (dst (lane pc 7 1)) &&
  addAt (pc+61) (dst (lane pc 7 2)) (dst (lane pc 7 3)) &&
  addAt (pc+62) (dst (pc+60)) (dst (pc+61)) &&
  atPC (pc+63) (.part x y (dst (pc+62)))

variable {z : Option Nat} {P f : Nat → Nat} {pc x y w : Nat}

theorem spine_sums (facts : Facts f pc 64) (sites : spine pc P x y)
    (bound : ∀ j < 64, f (P j) < 2^32)
    (init : ∀ k < 4, ∀ i < 2, Seed z (fun j => f (P j)) (2*k+i)
      (bits (f (dst (pc+k))) (32*i) 32))
    (scalar : G .add [f x,f y] w) :
    Summed z (fun j => f (P j)) w := by
  simp only [spine,Bool.and_eq_true,List.all_eq_true,List.mem_range] at sites
  obtain ⟨⟨⟨⟨rows,l⟩,r⟩,join⟩,parts⟩ := sites
  have last : f x = bits (f (dst (pc+62))) 0 32 ∧ f y = bits (f (dst (pc+62))) 32 32 :=
    facts.atPC _ (by omega) (by omega) parts
  rw [last.1,last.2] at scalar
  apply Strands.summed (A:=fun j k => f (dst (lane pc j k))) (u:=f (dst (pc+60)))
    (v:=f (dst (pc+61))) (t:=f (dst (pc+62))) _ bound
  refine ⟨init,?_,facts.atPC _ (by omega) (by omega) l,
    facts.atPC _ (by omega) (by omega) r,facts.atPC _ (by omega) (by omega) join,scalar⟩
  intro j hj k hk
  obtain ⟨p,a⟩ := rows j hj k hk
  refine ⟨f (dst (pc+(4+8*j+2*k))),facts.atPC _ (by omega) (by omega) p,?_⟩
  rw [show lane pc (j+1) k = pc+(4+8*j+2*k)+1 by unfold lane; split <;> omega]
  exact facts.atPC _ (by omega) (by omega) a

end Lachesis.FA4SplitContext.Partial.Read
