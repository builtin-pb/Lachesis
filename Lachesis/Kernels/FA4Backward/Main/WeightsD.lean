import Kernels.FA4Backward.Main.Weights

/-! # Derivatives in the two sets of 32 columns

The multiply reads the EX2 result in single precision. Its other input
is the packed difference of the incoming derivative and the dot from
preprocessing. Preserve the operand order for all bit patterns. -/

namespace Lachesis.Backward.Main.Segment
open Front Lachesis.Flow
open FA4Causal (G Half)
open FA4Causal.V (two)
open Lachesis.Float (bf16 f32)

set_option maxHeartbeats 1200000
set_option maxRecDepth 16384

variable {z : State} {e : Env Nat Place}

private structure DerivativeCode (p q a b g y d x r : Nat) : Prop where
  start : p ≤ a
  gap : a+2 < b
  stop : b+1 < q
  sub : backward.line a = (none,.alu (.flt .sub f32 2 .rn false false) d [.reg g,.reg y])
  pack : backward.line (a+1) = (none,.alu (.pack 32) (d+1) [.reg x,.reg (x+1)])
  mul : backward.line (a+2) =
    (none,.alu (.flt .mul f32 2 .rn false false) (d+2) [.reg (d+1),.reg d])
  split : backward.line b = (none,.unpack 32 [r-2,r-2+1] (.reg (d+2)))
  cvt : backward.line (b+1) =
    (none,.alu (.fcvt (.flt f32) bf16 2 1 .rn false false false) r [.reg (r-2+1),.reg (r-2)])

private theorem derivativeCode0 (i : Nat) (hi : i < 16) :
    DerivativeCode 2400 2480 (2400+3*i) (2448+2*i) (2120-i) (2121+i)
      (2137+3*i) (1733+8*i) (2187+3*i) := by
  interval_cases i <;> exact ⟨by decide,by decide,by decide,rfl,rfl,rfl,rfl,rfl⟩

private theorem derivativeCode1 (i : Nat) (hi : i < 16) :
    DerivativeCode 2520 2600 (2520+3*i) (2568+2*i) (2292-i) (2293+i)
      (2309+3*i) (1909+8*i) (2359+3*i) := by
  interval_cases i <;> exact ⟨by decide,by decide,by decide,rfl,rfl,rfl,rfl,rfl⟩

private theorem derivativeLane {p q a b g y d x r : Nat}
    (h : Values e z p q) (lo : 1701 ≤ p) (hi : q ≤ 2674)
    (code : DerivativeCode p q a b g y d x r) (k : Nat) (hk : k < 2)
    (hp : word z (x+k) < 2^32) :
    ∃ diff prod, G .sub [bits (word z g) (32*k) 32,bits (word z y) (32*k) 32] diff ∧
      G .mul [word z (x+k),diff] prod ∧ Half prod (bits (word z r) (16*k) 16) := by
  have pa := code.start
  have ab := code.gap
  have bq := code.stop
  have sub : (AluOp.flt .sub f32 2 .rn false false).gives
      [word z g,word z y] (word z d) = true :=
    h.alu lo hi a pa (by omega) _ _ _ code.sub
  have pk : (AluOp.pack 32).gives [word z x,word z (x+1)] (word z (d+1)) = true :=
    h.alu lo hi (a+1) (by omega) (by omega) _ _ _ code.pack
  have mul : (AluOp.flt .mul f32 2 .rn false false).gives
      [word z (d+1),word z d] (word z (d+2)) = true :=
    h.alu lo hi (a+2) (by omega) (by omega) _ _ _ code.mul
  obtain ⟨u,v⟩ := h.unpack b (by omega) (by omega) _ _ _ code.split
  have cv : (AluOp.fcvt (.flt f32) bf16 2 1 .rn false false false).gives
      [word z (r-2+1),word z (r-2)] (word z r) = true :=
    h.alu lo hi (b+1) (by omega) bq _ _ _ code.cvt
  have slice : word z (r-2+k) = bits (word z (d+2)) (32*k) 32 := by
    rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
    · exact u
    exact v
  have lane := two mul hk
  simp only [List.map_cons,List.map_nil,packed_word pk hk hp,← slice] at lane
  exact ⟨_,_,two sub hk,lane,rounded_word cv hk⟩

theorem Values.derivative0 (h : Values e z 2400 2480) (j : Nat) (hj : j < 32)
    (hp : word z (1733+8*(j/2)+j%2) < 2^32) :
    let w := word z
    ∃ diff prod, G .sub [bits (w (2120-j/2)) (32*(j%2)) 32,bits (w (2121+j/2)) (32*(j%2)) 32] diff ∧
      G .mul [w (1733+8*(j/2)+j%2),diff] prod ∧
      Half prod (bits (w (2187+3*(j/2))) (16*(j%2)) 16) :=
  derivativeLane h (by decide) (by decide) (derivativeCode0 (j/2) (by omega)) (j%2) (by omega) hp

theorem Values.derivative1 (h : Values e z 2520 2600) (j : Nat) (hj : j < 32)
    (hp : word z (1909+8*(j/2)+j%2) < 2^32) :
    let w := word z
    ∃ diff prod, G .sub [bits (w (2292-j/2)) (32*(j%2)) 32,bits (w (2293+j/2)) (32*(j%2)) 32] diff ∧
      G .mul [w (1909+8*(j/2)+j%2),diff] prod ∧
      Half prod (bits (w (2359+3*(j/2))) (16*(j%2)) 16) :=
  derivativeLane h (by decide) (by decide) (derivativeCode1 (j/2) (by omega)) (j%2) (by omega) hp

end Lachesis.Backward.Main.Segment
#print axioms Lachesis.Backward.Main.Segment.Values.derivative0
#print axioms Lachesis.Backward.Main.Segment.Values.derivative1
