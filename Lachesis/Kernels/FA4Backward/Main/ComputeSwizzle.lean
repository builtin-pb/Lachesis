import Kernels.FA4Backward.Main.ComputeColumns
import Kernels.FA4Backward.Main.Descriptors

/-! # The dS exchange uses the same swizzle as the paired dQ products

A compute lane writes four adjacent sixteen-byte pieces in the
logical row. The hardware XOR permutes the pieces, preserving the
order of all bytes inside each. -/

namespace Lachesis.Backward.Main.Compute
open Front Setup Script Lachesis.Flow

variable {S : Launches} {D : Setup S} {t u : S.Thread}
  {i n m k : Nat} {f : List Act} {done : List Record → Prop} {log : List Record}
set_option maxRecDepth 24576
set_option maxHeartbeats 2400000


open FA4Causal (spot spot_lt swizzle xor_split)
open Final (group)

def inner (t : S.Thread) := 128*(tid t%128) + 64*group t
def corner (t : S.Thread) := base t + inner t

def offset (t : S.Thread) (o j : Nat) :=
  o + spot (tid t%128) (32*group t + 8*j) 0

theorem corner_eq (h : Active D t) :
    AluOp.apply (.add 32) [base t,AluOp.apply (.or 32)
      [AluOp.apply (.shr 32 false) [bit128 (tid t),1],
       AluOp.apply (.and 32) [AluOp.apply (.shl 32) [tid t,7],16256]]] = corner t := by
  have key : ∀ i < 512, AluOp.apply (.or 32)
      [AluOp.apply (.shr 32 false) [bit128 i,1],
       AluOp.apply (.and 32) [AluOp.apply (.shl 32) [i,7],16256]] =
        128*(i%128) + 64*(i/128%2) := by decide +kernel
  rw [key _ (D.main_bounds t h.launch).1,a_add,corner,inner,Final.group_tid]
  exact Nat.mod_eq_of_lt (h.shared_lt (by omega))

variable {j o : Nat}

def pointer (p d : Nat) :=
  let a := AluOp.apply (.add 32) [p,d]
  AluOp.apply (.xor 32) [AluOp.apply (.and 32)
    [AluOp.apply (.shr 32 false) [a,3],112],a]

private theorem mask (x : Nat) : (x/8 &&& 112) = 16*(x/128%8) := by
  have a : (x/8 &&& 112) / 2^4 = x/8/2^4 % 2^3 := by
    rw [Nat.and_div_two_pow]
    rw [show 112 / 2^4 = 2^3 - 1 by decide,Nat.and_two_pow_sub_one_eq_mod]
  have b : (x/8 &&& 112) % 2^4 = 0 := by
    rw [Nat.and_mod_two_pow]
    exact Nat.and_zero _
  omega

private theorem ptr_nat (x a : Nat) (small : x+a < 2^32) :
    pointer x a = (x+a) ^^^ (16*((x+a)/128%8)) := by
  have hr : AluOp.apply (.shr 32 false) [x+a,3] = (x+a)/8 := by
    rw [a_shr_div (P:=8) rfl,Nat.mod_eq_of_lt small]
  have hm : AluOp.apply (.and 32) [(x+a)/8,112] = 16*((x+a)/128%8) :=
    (a_and (Nat.lt_of_le_of_lt Nat.and_le_right (by decide))).trans (mask (x+a))
  have hx : AluOp.apply (.xor 32) [16*((x+a)/128%8),x+a] =
      (x+a) ^^^ (16*((x+a)/128%8)) :=
    (a_xor (by omega) small).trans (Nat.xor_comm _ _)
  unfold pointer
  dsimp only
  rw [a_add,Nat.mod_eq_of_lt small,hr,hm]
  exact hx

private theorem ptr_spot (s r c : Nat) (ha : s%1024 = 0) (hc : c < 64) :
    (s + 128*r + 2*c) ^^^ (16*((s + 128*r + 2*c)/128%8)) =
      s + spot r c 0 := by
  have key := swizzle (R:=r) (c:=c) (y:=0) ha hc (by decide)
  have low : ∀ a : Nat, (a+8-0)%(128/16) = a%8 := by intro a; omega
  rw [low,Nat.add_zero] at key
  exact key

theorem swizzled (h : Active D t) (ho : o+16384 ≤ 231424) (ha : o%1024 = 0)
    (hj : j < 4) :
    pointer (corner t) (o+16*j) = base t + offset t o j := by
  have g := group_bound t
  have bound : inner t+(o+16*j) < 231424 := by unfold inner; omega
  have hb : corner t + (o+16*j) < 2^32 := by
    rw [corner,Nat.add_assoc]
    exact h.shared_lt bound
  have add : corner t + (o+16*j) = base t+o + 128*(tid t%128) + 2*(32*group t+8*j) := by
    unfold corner inner
    omega
  have aligned : (base t+o)%1024 = 0 := by unfold base PTX.ctaSharedWindow; omega
  rw [ptr_nat _ _ hb,add,offset,← Nat.add_assoc]
  exact ptr_spot _ _ _ aligned (by omega)

theorem piece (t : S.Thread) (o : Nat) (hj : j < 4) {r y : Nat} (hr : r < 8) (hy : y < 2) :
    offset t o j + 2*r+y =
      o + spot (tid t%128) (32*group t+8*j+r) y := by
  have g := group_bound t
  have key : ∀ v < 8, ∀ l < 8, ∀ z < 16,
      (16*v ^^^ l*16) + z = (16*v+z ^^^ l*16) := by decide +kernel
  have h1 := key (4*group t+j) (by omega) (tid t%128%8) (by omega) (2*r+y) (by omega)
  unfold offset spot
  dsimp only
  rw [Nat.add_zero,Nat.add_assoc (128*(tid t%128)) _ y,xor_split (by omega) (by omega),
    xor_split (by omega) (by omega),show 2*(32*group t+8*j) = 16*(4*group t+j) by omega,
    show 2*(32*group t+8*j+r)+y = 16*(4*group t+j)+(2*r+y) by omega,← h1]
  omega

theorem slot (t : S.Thread) (ho : o+16384 ≤ 231424) (ha : o%1024 = 0) (hj : j < 4) :
    offset t o j + 16 ≤ 231424 ∧ offset t o j%16 = 0 := by
  have g := group_bound t
  have last := piece t o hj (r:=7) (y:=1) (by decide) (by decide)
  have bound := spot_lt (R:=tid t%128) (c:=32*group t+8*j+7) (y:=1)
    (by omega) (by omega) (by decide)
  refine ⟨by omega,?_⟩
  have e : spot (tid t%128) (32*group t+8*j) 0 % 2^4 = 0 := by
    unfold spot
    dsimp only
    rw [Nat.xor_mod_two_pow,show (tid t%128%8*16)%2^4=0 by omega,Nat.xor_zero]
    omega
  unfold offset
  omega

end Lachesis.Backward.Main.Compute
#print axioms Lachesis.Backward.Main.Compute.swizzled
#print axioms Lachesis.Backward.Main.Compute.piece
