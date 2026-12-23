import Proofs.Kit.Value.Multiply
import Proofs.Kit.Kit

/-! # An element that a block-scaled multiply writes

`outs_scaled`: in the `h`-th CTA it spans, from what it read of A, of the B that holds the element's column, of the running sum, and of
the two cells that hold the row's and the column's scale factors. `packed_cell`: that is the element's cell of the word the CTA writes. -/
namespace Lachesis.Mma

variable {x : Mma} {f : List Nat → List Nat → (a b : { xs : List Nat // xs.length = x.kind.k }) → Nat → Option Nat}
  {row col c n : Nat} {A B : Val} {a b : Nat → Nat}

/-- The codes of the factors in a cell, the first in its low byte. -/
def codes (x : Mma) (w : Nat) : List Nat := (List.range (x.kind.k / x.kind.block.getD 1)).map fun q => bits w (8*q) 8

/-- The result at the `i`th element that the `h`-th of `k` CTAs writes, row `row`'s column `col`. -/
theorem outs_scaled {vs : List Val} {i k h u w : Nat} {sf : Scales} {SA SB : Val} (even : ∀ e, x.kind.width e = x.kind.bits) (hsc : x.scales = some sf) (h0 : sf.idA = 0 ∧ sf.idB = 0)
    (hcell : (x.cells k h)[i]? = some (row, col)) (hA : vs[0]? = some A) (hB : vs[1+col/(x.n/k)]? = some B)
    (ha : ∀ q < x.kind.k, A.part (x.kind.bits) (x.kind.k*row+q) = some (a q))
    (hb : ∀ q < x.kind.k, B.part (x.kind.bits) (x.kind.k*(col%(x.n/k))+q) = some (b q))
    (hC : (if x.accumulate then (vs[1+k]?).bind (·.part 32 i) else some 0) = some c)
    (hS : vs[1+k+x.accumulate.toNat]? = some SA) (hT : vs[1+k+x.accumulate.toNat+1]? = some SB)
    (hu : SA.part 32 row = some u) (hw : SB.part 32 (row/32*x.n+col) = some w) :
    (x.outs f vs k h)[i]? = some (f (codes x u) (codes x w) ⟨(List.range x.kind.k).map a,Numerics.operand_length⟩
      ⟨(List.range x.kind.k).map b,Numerics.operand_length⟩ c) := by
  have hk : 0 < x.kind.k := by cases x.kind <;> decide
  obtain ⟨_,hp,hpa⟩ := Val.parts hk ha
  obtain ⟨_,hq,hpb⟩ := Val.parts hk hb
  unfold outs
  simp only [even,List.getElem?_map,List.getElem?_zipIdx,hcell,
    Option.map_some,Option.bind_some,Option.bind_eq_bind,Nat.zero_add,hA,hB,hp,hq,hsc,Nat.add_zero,hS,hT,hu,hw,h0.1,h0.2,Option.getD_some]
  rw [hpa,hpb]
  split at hC
  next h =>
    obtain ⟨v,hv,hc'⟩ := Option.bind_eq_some_iff.mp hC
    rw [ite_eq_left h,hv,Option.bind_some,hc',Option.bind_some]; rfl
  next h => rw [ite_eq_right h,Option.some.inj hC]; rfl

/-- A write packs the elements of a result, 32 bits each. -/
theorem packed_cell {ws : List Nat} {os : List (Option Nat)} {j : Nat}
    (hlen : ws.length = os.length)
    (hz : ∀ p ∈ os.zip ws, p.2 < 2 ^ 32 ∧ p.1.all (· == p.2))
    (ho : os[j]? = some (some n)) :
    (Val.num (ws.foldr (fun w acc => w + 2 ^ 32 * acc) 0)).part 32 j = some n := by
  have hb : ∀ w ∈ ws, w < 2^32 := by
    intro w hw
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hw
    have hi' : i < os.length := hlen ▸ (List.getElem?_eq_some_iff.mp hi).1
    have h : (os.zip ws)[i]? = some (os[i],w) :=
      List.getElem?_zip_eq_some.mpr ⟨List.getElem?_eq_getElem hi',hi⟩
    exact (hz _ (List.mem_of_getElem? h)).1
  have hj : j < ws.length := hlen.symm ▸ (List.getElem?_eq_some_iff.mp ho).1
  have hw := List.getElem?_eq_getElem hj
  have h : (os.zip ws)[j]? = some (some n,ws[j]) := List.getElem?_zip_eq_some.mpr ⟨ho,hw⟩
  have he := (hz _ (List.mem_of_getElem? h)).2
  simp only [Option.all_some,beq_iff_eq] at he
  simp only [Val.part,bits_pack ws hb _ _ hw,he]

end Lachesis.Mma
