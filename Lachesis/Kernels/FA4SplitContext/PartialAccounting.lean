import Kernels.FA4SplitContext.PartialTotals

/-! # Forward accounting against any later reference

The previous totals have already been multiplied by the exact
product of the (nonnegative parts of the) remaining rescale factors.
A new weight therefore pays for all its future shifts once. The
absolute error of each new matrix product still adds once per block.
-/

namespace Lachesis.FA4SplitContext.Partial
set_option maxRecDepth 4096

structure Block (κ M D A O P H N : ℝ) : Prop where
  signed : |O| ≤ A
  absolute : A ≤ M*D
  nonneg : 0 ≤ D
  cap : D ≤ 2^16
  mass : |P-D| ≤ (8+93*κ)/2^24*D + 1/2^90
  magnitude : H ≤ A + ((65536+10+94*κ)/2^24*A + M/2^90)
  deviation : |N-O| ≤ (65536+10+94*κ)/2^24*A + M/2^90

structure Acc (z κ M D A O l n : ℝ) : Prop where
  signed : |O| ≤ A
  absolute : A ≤ M*D
  nonneg : 0 ≤ D
  cap : D ≤ z*2^16
  mass : |l-D| ≤ (8+93*κ+14*z)/2^24*D + z/2^70
  deviation : |n-O| ≤ (65536+10+94*κ+44*z)/2^24*A + 2.3*z/2^24*M

namespace Acc
variable {z B κ M D A O l n d a o P H N l' n' R : ℝ}

theorem empty (κ M : ℝ) : Acc 0 κ M 0 0 0 0 0 := by constructor <;> simp

theorem step (sz : Size B κ M) (hz : 0 ≤ z) (hu : z+1 ≤ B)
    (prev : Acc z κ M D A O l n) (cur : Block κ M d a o P H N)
    (den : |l'-(l+P)| ≤ 13/2^24*(l+P) + 1/2^80)
    (num : |n'-(n+N)| ≤ 42/2^24*(|n|+H) + 2.1/2^24*M) :
    Acc (z+1) κ M (D+d) (A+a) (O+o) l' n' := by
  have zmax : z ≤ 1024 := by linarith only [hu,sz.limit]
  have m0 : 0 ≤ M := by linarith only [sz.floor]
  have a0 := (abs_nonneg _).trans prev.signed
  have c0 := (abs_nonneg _).trans cur.signed
  refine ⟨(abs_add_le _ _).trans (add_le_add prev.signed cur.signed),
    by rw [mul_add]; exact add_le_add prev.absolute cur.absolute,
    add_nonneg prev.nonneg cur.nonneg,by linarith only [prev.cap,cur.cap],?_,?_⟩
  · have base : |l+P-(D+d)| ≤ (8+93*κ+14*z)/2^24*(D+d)+z/2^70+1/2^90 := by
      rw [add_sub_add_comm]
      exact (abs_add_le _ _).trans (by linarith only [prev.mass,cur.mass,mul_nonneg hz cur.nonneg])
    have non := add_nonneg prev.nonneg cur.nonneg
    have scaled : l+P ≤ 1.01*(D+d) + 1/2^59 := by
      linarith only [(abs_le.mp base).2,non,zmax,mul_le_mul_of_nonneg_right sz.small non,
        mul_le_mul_of_nonneg_right zmax non]
    exact (abs_sub_le _ (l+P) _).trans (by linarith only [base,den,scaled,non])
  have base : |n+N-(O+o)| ≤ (65536+10+94*κ+44*z)/2^24*(A+a)+2.3*z/2^24*M+M/2^90 := by
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans (by linarith only [prev.deviation,cur.deviation,mul_nonneg hz c0])
  have scaled : |n|+H ≤ 1.014*(A+a)+0.00015*M := by
    linarith only [abs_sub_abs_le_abs_sub n O,prev.signed,prev.deviation,cur.magnitude,
      mul_le_mul_of_nonneg_right sz.small (add_nonneg a0 c0),mul_le_mul_of_nonneg_right zmax a0,
      mul_le_mul_of_nonneg_right zmax m0,a0,c0,m0]
  exact (abs_sub_le _ (n+N) _).trans (by linarith only [base,num,scaled,a0,c0,m0])

open FA4Causal (value)
open Lachesis.Float (f32)
local notation "v[" x "]" => value f32 x

theorem totals {s w : Nat} (h : Acc z κ M D A O v[s] v[w]) (sz : Size B κ M)
    (count : z ≤ B) (ref : |R| ≤ κ) (low : 0.99 ≤ D)
    (fs : (f32.ex false s).fin) (fw : (f32.ex false w).fin) :
    Totals B κ M R D A O s w := by
  have m0 : 0 ≤ M := by linarith only [sz.floor]
  have a0 := (abs_nonneg _).trans h.signed
  refine ⟨sz,fs,fw,ref,low,by linarith only [h.cap,count,sz.limit],
    h.signed,h.absolute,?_,?_⟩
  · linarith only [h.mass,count,sz.limit,low,mul_nonneg sz.nonneg h.nonneg,
      mul_le_mul_of_nonneg_right count h.nonneg,mul_le_mul_of_nonneg_right sz.blocks h.nonneg]
  have bm := mul_le_mul_of_nonneg_right sz.blocks m0
  linarith only [h.deviation,a0,mul_nonneg sz.nonneg a0,mul_le_mul_of_nonneg_right sz.blocks a0,
    mul_le_mul_of_nonneg_right count a0,mul_le_mul_of_nonneg_right count m0,
    mul_le_mul_of_nonneg_left low (show 0 ≤ B*M by linarith only [bm,m0]),bm,m0]

end Acc
end Lachesis.FA4SplitContext.Partial
