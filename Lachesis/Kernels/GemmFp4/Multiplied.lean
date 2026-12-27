import Proofs.Kit.Step

/-! # A multiply's values through the record

A row of the left operand and a column of the right one supply their elements in increasing significance. Each element can therefore be established at its own bit offset in the actual read. The accumulator and the result are indexed by the elements written (`Mma.cells`), skipping any in masked lanes. Where the measured arithmetic fixes a result, the instruction's guard fixes that cell of the packed destination write.
-/

namespace Lachesis

/-- A run of `K` adjacent `w`-bit slices is the vector cut from their enclosing slice. -/
theorem Val.parts {v : Val} {w K r : Nat} {a : Nat → Nat} (hK : 0 < K)
    (h : ∀ k < K, v.part w (K*r+k) = some (a k)) :
    ∃ y, v.part (K*w) r = some y ∧
      (⟨(List.range K).map fun k => bits y (w*k) w,Numerics.operand_length⟩ :
        { xs : List Nat // xs.length = K }) = ⟨(List.range K).map a,Numerics.operand_length⟩ := by
  have hv := h 0 hK
  cases v <;> try contradiction
  rename_i n
  refine ⟨_,rfl,Subtype.ext ?_⟩
  apply List.map_congr_left
  intro k hk
  rw [List.mem_range] at hk
  have hw : w*k+w ≤ K*w := by
    rw [← Nat.mul_succ,Nat.mul_comm K w]
    exact Nat.mul_le_mul_left w hk
  have he := h k hk
  simp only [Val.part,bits,Option.some.injEq] at he ⊢
  rw [bits_mod _ _ _ _ hw,Nat.div_div_eq_div_mul,← pow_add,
    show K*w*r+w*k = w*(K*r+k) by ring]
  exact he

/-- Read one packed element from an enclosing word. A store may already
have discarded high bits beyond that word. -/
theorem Val.subpart {v : Val} {a w r y j : Nat} (hj : j < a)
    (h : v.part (a*w) r = some (y % 2^(a*w))) :
    v.part w (a*r+j) = some (y / 2^(w*j) % 2^w) := by
  have he : w*j+w ≤ a*w := by
    rw [← Nat.mul_succ,Nat.mul_comm a w]
    exact Nat.mul_le_mul_left w hj
  cases v <;> try contradiction
  simp only [Val.part,bits,Option.some.injEq] at h ⊢
  rw [← bits_mod y _ _ _ he,← h,bits_mod _ _ _ _ he,Nat.div_div_eq_div_mul,← pow_add,
    show a*w*r+w*j = w*(a*r+j) by ring]


namespace Mma

variable {x : Mma} {f : List Nat → List Nat → (a b : { xs : List Nat // xs.length = x.kind.k }) → Nat → Option Nat}
  {row col c n : Nat} {A B : Val} {a b : Nat → Nat}

/-- A CTA's cells of D, row by row, where no lane is masked. -/
theorem cells_side {k h : Nat} (hm : x.masks = []) (hr : row < x.m/k) (hc : col < x.n) :
    (x.cells k h)[x.n*row+col]? = some (row,col) := by
  rw [cells_of_masks hm,List.flatMap_def,flatten_getElem? (n := x.n) (fun _ h => by
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    simp) hc]
  simp [List.getElem?_range hr,List.getElem?_range hc]

/-- The codes of the factors in a cell, the first in its low byte. -/
def codes (x : Mma) (w : Nat) : List Nat := (List.range (x.kind.k / x.kind.block.getD 1)).map fun q => bits w (8*q) 8

/-- The result at the `i`th element that the `h`-th of `k` CTAs writes, row `row`'s column `col`. -/
theorem outs_scaled {vs : List Val} {i k h u w : Nat} {sf : Scales} {SA SB : Val} (even : ∀ e, x.kind.width e = x.kind.bits) (hsc : x.scales = some sf) (h0 : sf.idA = 0 ∧ sf.idB = 0)
    (hcell : (x.cells k h)[i]? = some (row, col)) (hA : vs[0]? = some A) (hB : vs[1+col/(x.n/k)]? = some B)
    (ha : ∀ q < x.kind.k, A.part (x.kind.bits) (x.kind.k*x.aRow row col k+q) = some (a q))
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

end Mma
end Lachesis
