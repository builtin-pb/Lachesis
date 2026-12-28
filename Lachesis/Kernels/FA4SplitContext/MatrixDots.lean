import Kernels.FA4SplitContext.MatrixPacked

/-! # One 16-term dot for each instruction and output cell

As in FA4Causal.Cast, only defined outputs of the model constrain the
packed word. The accumulator address uses the observed column count. -/
namespace Lachesis.FA4SplitContext.Tile.Matrix
open Front Flow Exec Prepare
open FA4Causal (Dots tcKey)
open Dispatch (Location Record)
variable {tm ac : Bool} {col n av bv row m A B C : Nat}

private theorem half {w i k : Nat} (hk : k<16) :
    Lachesis.bits (Lachesis.bits w (16*16*i) (16*16)) (16*k) 16 = Lachesis.bits w (16*(16*i+k)) 16 := by
  unfold Lachesis.bits
  rw [bits_mod _ _ _ _ (by omega),Nat.div_div_eq_div_mul,← pow_add]
  congr 3
  omega

set_option maxHeartbeats 900000 in
theorem packed_dots {f} (hf : (op tm ac col n av bv).arith Env.b300=some f)
    (pick : Nat → Nat) (hr : row<128) (hm : m<n) :
    Dots (fun k => Lachesis.bits A (16*(16*row+k)) 16)
      (fun k => Lachesis.bits B (16*(16*m+k)) 16)
      (if ac then Lachesis.bits C (32*(n*row+m)) 32 else 0)
      (Lachesis.bits (packedValue ((op tm ac col n av bv).outs f
        ([.num A,.num B] ++ if ac then [.num C] else [])) pick) (32*(n*row+m)) 32) := by
  have hk : MmaKind.f16.k = 16 := by decide +kernel
  have width : MmaKind.f16.width 1 = 16 := by decide +kernel
  have eq (N i : Nat) : (List.range MmaKind.f16.k).map
      (fun k => Lachesis.bits (Lachesis.bits N (MmaKind.f16.k*16*i) (MmaKind.f16.k*16)) (16*k) 16) =
      (List.range 16).map fun k => Lachesis.bits N (16*(16*i+k)) 16 := by
    rw [hk]
    exact List.map_congr_left fun k mem => half (List.mem_range.mp mem)
  have ar : (op tm ac col n av bv).arith Env.b300 =
      some (fun sa sb x y c => Numerics.dot tcKey Numerics.blackwell sa sb
        ⟨x.1,x.2.trans hk⟩ ⟨y.1,y.2.trans hk⟩ c) := by
    have base : (op false false 0 128 0 0).arith Env.b300 =
        some (fun sa sb x y c => Numerics.dot tcKey Numerics.blackwell sa sb
          ⟨x.1,x.2.trans hk⟩ ⟨y.1,y.2.trans hk⟩ c) := by rfl
    exact base
  obtain rfl := Option.some.inj (ar.symm.trans hf)
  intro v hv
  refine packedValue_cell ar pick ?_
  have addr := index_cell (tm:=tm) (ac:=ac) (col:=col) (av:=av) (bv:=bv) hr hm
  rw [Mma.outs]
  simp only [List.getElem?_map,List.getElem?_zipIdx,addr,Option.map_some,Nat.zero_add,
    show (op tm ac col n av bv).n=n from rfl,Nat.div_one,Nat.div_eq_of_lt hm,Nat.mod_eq_of_lt hm]
  cases ac <;> cases tm <;>
    simp [op,Val.part,Mma.aRow,Mma.dAt,Mma.splitD,Mma.dRow,width,eq] at hv ⊢ <;>
    exact hv

end Lachesis.FA4SplitContext.Tile.Matrix
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.packed_dots
