import Kernels.FA4Backward.Main.Equations

/-! # Probabilities in the two sets of 32 columns

The packed FMA uses two negative log normalizers and a duplicated
scale. The exponentials are scalar, and their conversion to a pair
of bf16 values reverses the order of the source operands. Keep the
same single precision result for the derivative and for that
conversion, including when the model permits a choice of bits.
-/

namespace Lachesis.Backward.Main.Segment
open Front Lachesis.Flow
open FA4Causal (G Half)
open FA4Causal.V (G_lt pack_parts two halves)
open Lachesis.Float (bf16 f32)

set_option maxHeartbeats 1200000
set_option maxRecDepth 16384

variable {z : State} {e : Env Nat Place}

/-- PC 2070 is the only definition of the packed scale. -/
theorem Values.scale (h : Values e z 2067 2196) (hs : word z 1279 = 0x3e0293ee) :
    word z 1729 = cat 32 0x3e0293ee 0x3e0293ee := by
  have eq : (AluOp.pack 32).gives [word z 1279,word z 1279] (word z 1729) = true :=
    h.alu (by decide) (by decide) 2070 (by decide) (by decide)
      (.pack 32) 1729 [.reg 1279,.reg 1279] rfl
  simpa [AluOp.gives,AluOp.unspec,AluOp.apply,AluOp.lanes,hs] using eq

private structure WeightCode (p q a b c l s d x r : Nat) : Prop where
  start : p ≤ a
  gap : a+3 ≤ b
  before : b+3 < c
  stop : c < q
  neg0 : backward.line a = (none,.alu (.flt .neg f32 1 .rn false false) d [.reg l])
  neg1 : backward.line (a+1) =
    (none,.alu (.flt .neg f32 1 .rn false false) (d+1) [.reg (l+1)])
  pack : backward.line (a+2) = (none,.alu (.pack 32) (d+2) [.reg d,.reg (d+1)])
  fma : backward.line b =
    (none,.alu (.flt .fma f32 2 .rn false false) (x-3) [.reg s,.reg 1729,.reg (d+2)])
  split : backward.line (b+1) = (none,.unpack 32 [x-2,x-1] (.reg (x-3)))
  exp0 : backward.line (b+2) = (none,.approx .ex2 true x [.reg (x-2)])
  exp1 : backward.line (b+3) = (none,.approx .ex2 true (x+1) [.reg (x-1)])
  cvt : backward.line c =
    (none,.alu (.fcvt (.flt f32) bf16 2 1 .rn false false false) r [.reg (x+1),.reg x])

private theorem weightCode0 (i : Nat) (hi : i < 16) :
    WeightCode 2067 2196 (if i = 0 then 2067 else 2068+7*i) (2071+7*i) (2180+i)
      (1694+2*i) (1341-i) (if i = 0 then 1726 else 1727+8*i) (1733+8*i) (1855+i) := by
  interval_cases i <;> exact ⟨by decide,by decide,by decide,by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem weightCode1 (i : Nat) (hi : i < 16) :
    WeightCode 2209 2337 (2209+7*i) (2212+7*i) (2321+i)
      (1871+2*i) (1389-i) (1903+8*i) (1909+8*i) (2031+i) := by
  interval_cases i <;> exact ⟨by decide,by decide,by decide,by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- A pair read back through its individual 32-bit lanes. The
hypothesis on width is needed only for the selected source register. -/
theorem packed_word {r a k : Nat}
    (h : (AluOp.pack 32).gives [word z a,word z (a+1)] (word z r) = true)
    (hk : k < 2) (fit : word z (a+k) < 2^32) :
    bits (word z r) (32*k) 32 = word z (a+k) := by
  rw [← Nat.mod_eq_of_lt fit]
  rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
  · exact (pack_parts h).1
  exact (pack_parts h).2

/-- The hardware order of operands to the packed bf16 conversion. -/
theorem rounded_word {r a k : Nat}
    (h : (AluOp.fcvt (.flt f32) bf16 2 1 .rn false false false).gives
      [word z (a+1),word z a] (word z r) = true)
    (hk : k < 2) :
    Half (word z (a+k)) (bits (word z r) (16*k) 16) := by
  rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
  · exact (halves h).1
  exact (halves h).2.1

private theorem weightLane {p q a b c l s d x r : Nat}
    (h : Values e z p q) (lo : 1701 ≤ p) (hi : q ≤ 2674)
    (hs : word z 1729 = cat 32 0x3e0293ee 0x3e0293ee)
    (code : WeightCode p q a b c l s d x r) (k : Nat) (hk : k < 2) :
    ∃ neg arg, G .neg [word z (l+k)] neg ∧
      G .fma [bits (word z s) (32*k) 32,0x3e0293ee,neg] arg ∧
      Float.Holds .ex2 true [arg] (word z (x+k)) ∧
      Half (word z (x+k)) (bits (word z r) (16*k) 16) := by
  have pa := code.start
  have ab := code.gap
  have bc := code.before
  have cq := code.stop
  have neg : G .neg [word z (l+k)] (word z (d+k)) := by
    rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
    · exact h.alu lo hi a pa (by omega) _ _ _ code.neg0
    exact h.alu lo hi (a+1) (by omega) (by omega) _ _ _ code.neg1
  have pk : (AluOp.pack 32).gives [word z d,word z (d+1)] (word z (d+2)) = true :=
    h.alu lo hi (a+2) (by omega) (by omega) _ _ _ code.pack
  have sc : bits (word z 1729) (32*k) 32 = 0x3e0293ee := by
    rw [hs]
    interval_cases k <;> rfl
  have fm : (AluOp.flt .fma f32 2 .rn false false).gives
      [word z s,word z 1729,word z (d+2)] (word z (x-3)) = true :=
    h.alu lo hi b (by omega) (by omega) _ _ _ code.fma
  have lane := two fm hk
  simp only [List.map_cons,List.map_nil,sc,packed_word pk hk (G_lt neg)] at lane
  obtain ⟨u,v⟩ := h.unpack (b+1) (by omega) (by omega) _ _ _ code.split
  have cv : (AluOp.fcvt (.flt f32) bf16 2 1 .rn false false false).gives
      [word z (x+1),word z x] (word z r) = true :=
    h.alu lo hi c (by omega) cq _ _ _ code.cvt
  refine ⟨_,_,neg,lane,?_,rounded_word cv hk⟩
  rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
  · have ex := h.ex2 (b+2) (by omega) (by omega) _ _ code.exp0
    rw [u] at ex
    exact ex
  have ex := h.ex2 (b+3) (by omega) (by omega) _ _ code.exp1
  rw [v] at ex
  exact ex

theorem Values.probability0 (h : Values e z 2067 2196) (hs : word z 1279 = 0x3e0293ee)
    (j : Nat) (hj : j < 32) :
    let w := word z
    ∃ neg arg, G .neg [w (1694+j)] neg ∧
      G .fma [bits (w (1341-j/2)) (32*(j%2)) 32,0x3e0293ee,neg] arg ∧
      Float.Holds .ex2 true [arg] (w (1733+8*(j/2)+j%2)) ∧
      Half (w (1733+8*(j/2)+j%2)) (bits (w (1855+j/2)) (16*(j%2)) 16) := by
  have data := weightLane h (by decide) (by decide) (h.scale hs)
    (weightCode0 (j/2) (by omega)) (j%2) (by omega)
  rw [show 1694+2*(j/2)+j%2 = 1694+j by omega] at data
  exact data

theorem Values.probability1 (h : Values e z 2209 2337)
    (hs : word z 1729 = cat 32 0x3e0293ee 0x3e0293ee) (j : Nat) (hj : j < 32) :
    let w := word z
    ∃ neg arg, G .neg [w (1871+j)] neg ∧
      G .fma [bits (w (1389-j/2)) (32*(j%2)) 32,0x3e0293ee,neg] arg ∧
      Float.Holds .ex2 true [arg] (w (1909+8*(j/2)+j%2)) ∧
      Half (w (1909+8*(j/2)+j%2)) (bits (w (2031+j/2)) (16*(j%2)) 16) := by
  have data := weightLane h (by decide) (by decide) hs
    (weightCode1 (j/2) (by omega)) (j%2) (by omega)
  rw [show 1871+2*(j/2)+j%2 = 1871+j by omega] at data
  exact data

end Lachesis.Backward.Main.Segment
#print axioms Lachesis.Backward.Main.Segment.Values.probability0
#print axioms Lachesis.Backward.Main.Segment.Values.probability1
