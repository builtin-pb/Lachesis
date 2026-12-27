import Kernels.SparseAttention.GeometryIssue

/-!
# Reading the word a product wrote

Look up a cell by its logical row and column. Only the index of the A row
depends on whether A is in Tensor Memory. The old D word, if read, occupies
the same place in its packed operand as the result does in the packed write.
-/

namespace Lachesis.SparseAttention.Layout
open Front

variable {h j m n r z y c : Nat}

theorem rows16_at {f : Nat → Nat → Nat → Nat} (hr : r < m) (hz : z < 16) (hy : y < 2) :
    (rows16 c m f)[2*(16*r+z)+y]? = some (sm c (f r z y)) := by
  have two {i : Nat} : ((List.range 16).flatMap fun z =>
      (List.range 2).map fun y => sm c (f i z y)).length = 32 := by
    simp [List.length_flatMap]
  rw [rows16, List.flatMap_def, show 2*(16*r+z)+y = 32*r+(2*z+y) by omega,
    flatten_getElem? (n := 32) (fun l hl => by rcases List.mem_map.mp hl with ⟨_,_,rfl⟩; exact two)
      (show 2*z+y < 32 by omega), List.getElem?_map, List.getElem?_range hr, Option.map_some, Option.bind_some,
    List.flatMap_def, flatten_getElem? (n := 2)
      (fun l hl => by rcases List.mem_map.mp hl with ⟨_,_,rfl⟩; simp) hy]
  simp [List.getElem?_range hz, List.getElem?_range hy]

theorem q_at {i : Nat} (hr : r < 128) (hz : z < 16) :
    (rectangle c (qCol i) 128 8)[8*r+z/2]? = some (.cell c r (qCol i+z/2)) := by
  have hz' : z/2 < 8 := by omega
  rw [rectangle, List.flatMap_def,
    flatten_getElem? (n := 8) (fun l hl => by rcases List.mem_map.mp hl with ⟨_,_,rfl⟩; simp) hz']
  simp [List.getElem?_range hr, List.getElem?_range hz']

/-- A BF16 slice within one word of Q. -/
theorem q_half (A r : Nat) (_hz : z < 16) :
    bits (bits A (32*(8*r+z/2)) 32) (16*(z%2)) 16 = bits A (16*(16*r+z)) 16 := by
  unfold bits
  rw [bits_mod _ _ _ _ (by omega), Nat.div_div_eq_div_mul, ← pow_add,
    show 32*(8*r+z/2)+16*(z%2) = 16*(16*r+z) by omega]

private theorem row (A r : Nat) :
    ((List.range 16).map fun z => bits (bits A (16*16*r) (16*16)) (16*z) 16) =
      (List.range 16).map fun z => bits A (16*(16*r+z)) 16 := by
  refine List.map_congr_left fun z hz => ?_
  have := List.mem_range.mp hz
  unfold bits
  rw [bits_mod _ _ _ _ (by omega), Nat.div_div_eq_div_mul, ← pow_add,
    show 16*16*r+16*z = 16*(16*r+z) by omega]

section
variable {x : Mma} {A B C : Nat} {vs : List Val}
    {f : List Nat → List Nat → (a b : { xs : List Nat // xs.length = x.kind.k }) → Nat → Option Nat}

private theorem at_out (hk : x.kind = .wsF16) (hm : x.masks = []) (hs : x.scales = none)
    (ha : vs[0]? = some (.num A)) (hb : vs[1]? = some (.num B))
    (hc : x.accumulate = true → vs[2]? = some (.num C)) (hh : h < x.m) (hj : j < x.n) :
    (x.outs f vs)[x.n*h+j]? = some (f [] []
      ⟨(List.range x.kind.k).map (fun z => bits A (16*(16*x.aRow h j 1+z)) 16), Numerics.operand_length⟩
      ⟨(List.range x.kind.k).map (fun z => bits B (16*(16*j+z)) 16), Numerics.operand_length⟩
      (if x.accumulate then bits C (32*(x.n*h+j)) 32 else 0)) := by
  have k16 : x.kind.k = 16 := by rw [hk]; rfl
  have width (a : Nat) : x.kind.width a = 16 := by
    rw [MmaKind.width_unscaled (by rw [hk]; rfl), hk]; rfl
  unfold Mma.outs
  rw [List.getElem?_map,List.getElem?_zipIdx,Mma.cells_get hm hh hj]
  simp only [Option.map_some,Nat.zero_add,Nat.div_one,Nat.div_eq_of_lt hj,Nat.mod_eq_of_lt hj,
    Nat.add_zero,ha,hb,hs,width,Val.part,Option.bind_eq_bind,Option.bind_some]
  have row' (A r : Nat) :
      ((List.range x.kind.k).map fun z => bits (bits A (x.kind.k*16*r) (x.kind.k*16)) (16*z) 16) =
        (List.range x.kind.k).map fun z => bits A (16*(16*r+z)) 16 := by
    rw [k16]; exact row _ _
  simp only [row']
  cases e : x.accumulate with
  | false => simp only [Bool.false_eq_true,↓reduceIte]
  | true => simp only [↓reduceIte,show 1+1 = 2 from rfl,hc e,Option.bind_some]

/-- Numerical clause used for each instruction of either Chain. It allows any
32-bit result exactly when the measured arithmetic leaves it open. -/
theorem word (hk : x.kind = .wsF16) (hm : x.masks = []) (hs : x.scales = none)
    (hf : x.arith Env.b300 = some f)
    (ha : vs[0]? = some (.num A)) (hb : vs[1]? = some (.num B))
    (hc : x.accumulate = true → vs[2]? = some (.num C)) (hh : h < x.m) (hj : j < x.n) (v : Pick) :
    let w := bits (written x f vs v) (32*(x.n*h+j)) 32
    w < 2^32 ∧ ∀ z, f [] []
      ⟨(List.range x.kind.k).map (fun z => bits A (16*(16*x.aRow h j 1+z)) 16), Numerics.operand_length⟩
      ⟨(List.range x.kind.k).map (fun z => bits B (16*(16*j+z)) 16), Numerics.operand_length⟩
      (if x.accumulate then bits C (32*(x.n*h+j)) 32 else 0) = some z → w = z := by
  have bound : ∀ w ∈ words x f vs v, w < 2^32 := by
    intro w hw
    obtain ⟨⟨e,i⟩,_,rfl⟩ := List.mem_map.mp hw
    exact Nat.mod_lt _ (by decide)
  refine ⟨Nat.mod_lt _ (by decide),fun z he => ?_⟩
  have hout := (at_out (f := f) hk hm hs ha hb hc hh hj).trans (congrArg some he)
  have hz := Mma.word_of_out hf (List.mem_of_getElem? hout)
  unfold written
  apply bits_pack _ bound
  rw [words,List.getElem?_map,List.getElem?_zipIdx,hout]
  simp only [Option.map_some, Option.getD_some, Nat.mod_eq_of_lt hz]

end

end Lachesis.SparseAttention.Layout
