import Kernels.MoeDispatch.Results

/-! # A lane's eight sums and four packed words

Number the two halves of each input word by their bit offsets, 0 and 16.
Both loop bodies use the same input matrix. Its row k is
the vector loaded through compact pointer k. Only the first n rows count. -/

namespace Lachesis.Dispatch.Combine
open Lachesis.Float (bf16 f32)

/-- A source column in the order in which the warp compacted it. -/
def column (n : Nat) (src : Nat → Nat → Nat) (w h : Nat) : List Nat :=
  (List.range n).map fun k => bits (src k w) h 16

def padded (n : Nat) (src : Nat → Nat → Nat) : Prop :=
  ∀ k, n ≤ k → ∀ w < 4, src k w = 0

variable {n w h : Nat} {src : Nat → Nat → Nat}

theorem get_column (hs : padded n src) (hw : w < 4) (k : Nat) :
    (column n src w h).getD k 0 = bits (src k w) h 16 := by
  by_cases hk : k < n
  · simp [column,List.getD_eq_getElem?_getD,hk]
  · have hl : (column n src w h).length ≤ k := by simp [column,Nat.le_of_not_lt hk]
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none hl,hs k (Nat.le_of_not_lt hk) w hw]
    simp [bits]

theorem short_sum {x y z : Nat} (hn : n ≤ 2) (hs : padded n src) (hw : w < 4)
    (hx : (AluOp.fcvt (.flt bf16) f32 1 1 .rn false false false).gives [bits (src 0 w) h 16] x)
    (hy : (AluOp.fcvt (.flt bf16) f32 1 1 .rn false false false).gives [bits (src 1 w) h 16] y)
    (hz : (AluOp.flt .add f32 1 .rn true false).gives [x,y] z) :
    combineSum (column n src w h) z := by
  have len : (column n src w h).length ≤ 2 := by simpa [column] using hn
  simp only [combineSum,ite_eq_left len,get_column hs hw]
  exact ⟨x,y,hx,hy,hz⟩

theorem long_sum {x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ a b c d l r z : Nat}
    (hn : 2 < n) (hs : padded n src) (hw : w < 4)
    (h₀ : (AluOp.fcvt (.flt bf16) f32 1 1 .rn false false false).gives [bits (src 0 w) h 16] x₀)
    (h₁ : (AluOp.fcvt (.flt bf16) f32 1 1 .rn false false false).gives [bits (src 1 w) h 16] x₁)
    (ha : (AluOp.flt .add f32 1 .rn true false).gives [x₀,x₁] a)
    (h₂ : (AluOp.fcvt (.flt bf16) f32 1 1 .rn false false false).gives [bits (src 2 w) h 16] x₂)
    (h₃ : (AluOp.fcvt (.flt bf16) f32 1 1 .rn false false false).gives [bits (src 3 w) h 16] x₃)
    (hb : (AluOp.flt .add f32 1 .rn true false).gives [x₂,x₃] b)
    (h₄ : (AluOp.fcvt (.flt bf16) f32 1 1 .rn false false false).gives [bits (src 4 w) h 16] x₄)
    (h₅ : (AluOp.fcvt (.flt bf16) f32 1 1 .rn false false false).gives [bits (src 5 w) h 16] x₅)
    (hc : (AluOp.flt .add f32 1 .rn true false).gives [x₄,x₅] c)
    (h₆ : (AluOp.fcvt (.flt bf16) f32 1 1 .rn false false false).gives [bits (src 6 w) h 16] x₆)
    (h₇ : (AluOp.fcvt (.flt bf16) f32 1 1 .rn false false false).gives [bits (src 7 w) h 16] x₇)
    (hd : (AluOp.flt .add f32 1 .rn true false).gives [x₆,x₇] d)
    (hl : (AluOp.flt .add f32 1 .rn true false).gives [a,b] l)
    (hr : (AluOp.flt .add f32 1 .rn true false).gives [c,d] r)
    (hz : (AluOp.flt .add f32 1 .rn true false).gives [l,r] z) :
    combineSum (column n src w h) z := by
  have len : ¬ (column n src w h).length ≤ 2 := by simpa [column] using Nat.not_le_of_lt hn
  simp only [combineSum,ite_eq_right len,get_column hs hw]
  exact ⟨a,b,c,d,l,r,⟨_,_,h₀,h₁,ha⟩,⟨_,_,h₂,h₃,hb⟩,⟨_,_,h₄,h₅,hc⟩,⟨_,_,h₆,h₇,hd⟩,hl,hr,hz⟩

/-- The same packing specification applies to both loop bodies. -/
def Packed (n : Nat) (src : Nat → Nat → Nat) (out : Nat → Nat) : Prop :=
  ∀ w < 4, ∃ lo hi, combineSum (column n src w 0) lo ∧ combineSum (column n src w 16) hi ∧
    (AluOp.fcvt (.flt f32) bf16 2 1 .rn false false false).gives [hi,lo] (out w)

end Lachesis.Dispatch.Combine
