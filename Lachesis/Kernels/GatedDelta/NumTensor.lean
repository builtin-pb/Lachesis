import Kernels.GatedDelta.NumCorrection
import Kernels.GatedDelta.ProductCells
import Kernels.GatedDelta.Layout

/-! # A tensor core's product, element by element -/

namespace Lachesis.GatedDelta
open Front Flow
open Lachesis.Float (bf16 f32)

/-- Products one after another, each on the word of the one before. -/
theorem Product.chain {op : Numerics.Instr} {width : Nat} {a b r : Nat → Nat} : ∀ {n : Nat},
    (∀ i < n, Product op width 1 (fun x => a (width*i + x)) (fun x => b (width*i + x)) (r i) (r (i+1))) → Product op width n a b (r 0) (r n)
  | 0, _ => ⟨r,rfl,rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | n+1, h => .snoc (chain fun i hi => h i (by omega)) (h n (by omega))

namespace Slice
variable (x : Slice)

theorem flat_at {α : Type} {f : Nat → Nat → α} {m n r j : Nat} (hr : r < m) (hj : j < n) :
    ((List.range m).flatMap fun r => (List.range n).map (f r))[n*r+j]? = some (f r j) := by
  induction m generalizing r with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ,List.flatMap_append]
    have len : ((List.range m).flatMap fun r => (List.range n).map (f r)).length = n*m := by
      rw [List.length_flatMap]; simp [Nat.mul_comm]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr with h | rfl
    · have : n*r+j < n*m := by calc n*r+j < n*(r+1) := by rw [Nat.mul_succ]; omega
                                    _ ≤ n*m := Nat.mul_le_mul_left _ h
      rw [List.getElem?_append_left (by rw [len]; exact this)]; exact ih h
    · rw [List.getElem?_append_right (by rw [len]; omega),len,Nat.add_sub_cancel_left]; simp [hj]

/-- **An element of a product**: its cell, and its word from the numbers of A's row, of B's row and of the cell before. -/
theorem word {c : Nat} {u : Told} {v : Pick} {A B C : Nat} (ha : u.unit 0 0 = .num A) (hb : u.unit 0 1 = .num B) (hc : x.acc = true → u.unit 0 2 = .num C)
    {r j : Nat} (hr : r < x.shape.id.m) (hj : j < x.shape.id.n) :
    (x.dCells c)[x.shape.id.n*r+j]? = some (.cell c (x.op.dRow r) (x.dst+j)) ∧
    ∃ w, (x.words c u v)[x.shape.id.n*r+j]? = some w ∧ Product .tc 16 1 (fun y => bits A (16*(16*r+y)) 16) (fun y => bits B (16*(16*j+y)) 16) (if x.acc then bits C (32*(x.shape.id.n*r+j)) 32 else 0) w := by
  refine ⟨flat_at hr hj,?_⟩
  have cut (N i y : Nat) (hy : y < 16) : bits (bits N (16*16*i) (16*16)) (16*y) 16 = bits N (16*(16*i+y)) 16 := by
    unfold bits
    rw [bits_mod _ _ _ _ (by omega),Nat.div_div_eq_div_mul,← pow_add]
    congr 3; omega
  have line (N i : Nat) : ((List.range 16).map fun y => bits (bits N (16*16*i) (16*16)) (16*y) 16) = (List.range 16).map fun y => bits N (16*(16*i+y)) 16 :=
    List.map_congr_left fun y hy => cut N i y (List.mem_range.mp hy)
  have at_ : (x.op.outs (Numerics.dot key Numerics.blackwell) ((List.range (x.reads c).length).map (u.unit 0)) 1 0)[x.shape.id.n*r+j]? =
      some (Numerics.dot key Numerics.blackwell [] [] ⟨(List.range 16).map fun y => bits A (16*(16*r+y)) 16,Numerics.operand_length⟩
        ⟨(List.range 16).map fun y => bits B (16*(16*j+y)) 16,Numerics.operand_length⟩ (if x.acc then bits C (32*(x.shape.id.n*r+j)) 32 else 0)) := by
    unfold Mma.outs
    have hn : x.op.n = x.shape.id.n := rfl
    have hk : x.op.kind.k = 16 := by change MmaKind.f16.k = 16; decide +kernel
    have wa : x.op.kind.width x.op.atype = 16 := by change MmaKind.f16.width x.shape.id.atype = 16; cases x.shape <;> decide +kernel
    have wb : x.op.kind.width x.op.btype = 16 := by change MmaKind.f16.width x.shape.id.btype = 16; cases x.shape <;> decide +kernel
    have v0 : ((List.range (x.reads c).length).map (u.unit 0))[0]? = some (.num A) := by rw [← ha]; unfold reads; cases x.acc <;> rfl
    have v1 : ((List.range (x.reads c).length).map (u.unit 0))[1+0]? = some (.num B) := by rw [← hb]; unfold reads; cases x.acc <;> rfl
    have v2 (h : x.acc = true) : ((List.range (x.reads c).length).map (u.unit 0))[1+1]? = some (.num C) := by rw [← hc h]; unfold reads; rw [h]; rfl
    have hs : x.op.scales = none := rfl
    generalize (List.range (x.reads c).length).map (u.unit 0) = vs at v0 v1 v2 ⊢
    have hacc : x.op.accumulate = x.acc := rfl
    simp only [List.getElem?_map,List.getElem?_zipIdx,x.allCells,x.aRow,flat_at hr hj,Option.map_some,Nat.zero_add,Nat.div_one,hn,Nat.div_eq_of_lt hj,Nat.mod_eq_of_lt hj,hk,wa,wb,v0,v1,hs,hacc,
      Val.part,Option.bind_eq_bind,Option.bind_some,line]
    cases e : x.acc with
    | false => simp only [Bool.false_eq_true,↓reduceIte,Option.bind_some]; rfl
    | true => simp only [↓reduceIte,v2 e,Option.bind_some]; rfl
  refine ⟨_,by unfold words; simp only [List.getElem?_map,List.getElem?_zipIdx,at_,Option.map_some,Nat.zero_add]; rfl,?_⟩
  refine ⟨fun n => if n = 0 then (if x.acc then bits C (32*(x.shape.id.n*r+j)) 32 else 0) else _,rfl,rfl,fun n hn => ?_⟩
  obtain rfl : n = 0 := by omega
  refine ⟨Nat.mod_lt _ (by decide),fun v hv => ?_⟩
  simp only [Nat.mul_zero,Nat.zero_add,↓reduceIte] at hv
  have hv : Numerics.dot key Numerics.blackwell [] [] _ _ _ = some v := hv
  have lt := dot_lt (K := key) (.inl rfl) (by split; exact Nat.mod_lt _ (by decide); decide) hv
  simp only [Nat.zero_add,Nat.one_ne_zero,↓reduceIte]
  exact (congrArg (fun o => Option.getD o _ % 2^32) hv).trans (Nat.mod_eq_of_lt lt)

/-! ## Where a panel's elements lie -/

/-- The offset of the element `(r, j)` in a matrix of 64 rows whose columns lie in tiles of 64. -/
def _root_.Lachesis.GatedDelta.entry (r j : Nat) : Nat := 8192*(j/64) + Inverse.cell 0 r (j%64)

theorem and112 (a : Nat) : a &&& 112 = 16*(a/16%8) := by
  have low : ∀ x < 128, x &&& 112 = 16*(x/16%8) := by decide +kernel
  have : a &&& 112 = (a%128) &&& 112 := by
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_and,Nat.testBit_and,show 128 = 2^7 from rfl,Nat.testBit_mod_two_pow]
    by_cases h : j < 7
    · simp [h]
    · rw [show Nat.testBit 112 j = false from Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 112 < 2^7) (Nat.pow_le_pow_right (by decide) (by omega)))]; simp
  rw [this,low _ (Nat.mod_lt _ (by decide))]; omega

private theorem swizzled {a : Nat} : a ^^^ (16*((a/128+8-0)%(128/16))) = a ^^^ ((a/8) &&& 112) := by
  rw [and112]; congr 2; omega

/-- A row of 16 elements of an upright panel. -/
theorem upright {B h t r j : Nat} (hB : B%1024 = 0) (ht : t < 4) (hj : j < 16) (hr : r < 64) :
    (desc false (B + 8192*h + 32*t)).address false 2 r j = 1024 + B + entry r (64*h + 16*t + j) := by
  simp only [desc,Desc.address,adr,Bool.false_eq_true,↓reduceIte,show ¬128 = 0 by decide,swizzled]
  have := Inverse.cell_add (m := 1024 + B + 8192*h) (i := r) (j := 16*t+j) (by omega)
  refine Eq.trans ?_ (show Inverse.cell (1024 + B + 8192*h) r (16*t+j) = _ by
    unfold entry; rw [this,show (64*h+16*t+j)/64 = h by omega,show (64*h+16*t+j)%64 = 16*t+j by omega]; omega)
  unfold Inverse.cell
  dsimp only
  rw [show 1024+(B+8192*h+32*t) + 1024*(r/8) + 128*(r%8) + 2*j = 1024+B+8192*h + 2*(64*r+(16*t+j)) by omega]

/-- A column of 16 elements of a turned panel. -/
theorem turned {B i r j : Nat} (hB : B%1024 = 0) (hi : i < 4) (hj : j < 16) (hr : r < 128) :
    (desc true (B + 2048*i)).address true 2 r j = 1024 + B + entry (16*i + j) r := by
  simp only [desc,Desc.address,adr,↓reduceIte,show ¬128 = 0 by decide,swizzled]
  have := Inverse.cell_add (m := 1024 + B + 8192*(r/64)) (i := 16*i+j) (j := r%64) (by omega)
  refine Eq.trans ?_ (show Inverse.cell (1024 + B + 8192*(r/64)) (16*i+j) (r%64) = _ by unfold entry; rw [this]; omega)
  unfold Inverse.cell
  dsimp only
  rw [show 1024+(B+2048*i) + 2*(r%(128/2)) + 8192*(r/(128/2)) + 128*(j%8) + 1024*(j/8) = 1024+B+8192*(r/64) + 2*(64*(16*i+j)+r%64) by omega]

end Slice
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Slice.word
