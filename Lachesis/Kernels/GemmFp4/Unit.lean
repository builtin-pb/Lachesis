import Kernels.GemmFp4.Matrix
import Kernels.GemmFp4.Multiplied
import Kernels.GemmFp4.Accumulate

/-! # What the packed write of a two-CTA multiply contains -/

namespace Lachesis.GemmFp4
open Lachesis.Numerics (operand_length scaledKey gst)

/-- The unit's write in terms of its reads, following the packing in `Instr.step`.
The three matrix reads are followed by the previous accumulator, if any, and the two scale reads. -/
def Packed (xa x₀ x₁ ya yb : Val) (prev : Option Val) (w : Val) : Prop :=
  ∃ (d a b sa sb h : Nat) (pick : Nat → Nat), let op := product d a b sa sb prev.isSome
    ∃ f, op.arith Env.b300 = some f ∧
      w = .num (((op.outs f (xa :: x₀ :: x₁ :: (prev.toList ++ [ya,yb])) 2 h).zipIdx.map fun (e, i) =>
        e.getD (pick (Nat.pair h i)) % 2 ^ 32).foldr (fun u v => u + 2 ^ 32 * v) 0)

/-- A path that is `scaledKey`'s, whatever way its number of terms is written. -/
theorem of_path {k : Nat} (hk : k = 64) {o : Option (List Nat → List Nat → (a b : {xs : List Nat // xs.length = k}) → Nat → Option Nat)}
    (path : HEq o (some (Numerics.dot scaledKey gst))) :
    ∃ f, o = some f ∧ ∀ (U V : List Nat) (A B : Nat → Nat) (x : Nat), f U V ⟨(List.range k).map A,operand_length⟩ ⟨(List.range k).map B,operand_length⟩ x =
      Numerics.dot scaledKey gst U V ⟨(List.range 64).map A,operand_length⟩ ⟨(List.range 64).map B,operand_length⟩ x := by
  subst hk; cases path; exact ⟨_,rfl,fun _ _ _ _ _ => rfl⟩

theorem shape : MmaKind.mxf4nvf4.k = 64 ∧ MmaKind.mxf4nvf4.bits = 4 ∧ MmaKind.mxf4nvf4.block = some 16 := by decide

theorem arith_dot (d a b sa sb : Nat) (acc : Bool) : let op := product d a b sa sb acc
    ∃ f, op.arith Env.b300 = some f ∧ ∀ (U V : List Nat) (A B : Nat → Nat) (x : Nat),
    f U V ⟨(List.range op.kind.k).map A,operand_length⟩ ⟨(List.range op.kind.k).map B,operand_length⟩ x =
      Numerics.dot scaledKey gst U V ⟨(List.range 64).map A,operand_length⟩ ⟨(List.range 64).map B,operand_length⟩ x := by
  refine of_path (k := MmaKind.mxf4nvf4.k) shape.1 ?_
  dsimp [Mma.arith,product]
  rw [shape.1]
  rfl

private theorem packed_cell {os : List (Option Nat)} {j z : Nat} (h : Nat) (pick : Nat → Nat)
    (hz : z < 2^32) (ho : os[j]? = some (some z)) :
    (Val.num ((os.zipIdx.map fun (e,i) => e.getD (pick (Nat.pair h i)) % 2 ^ 32).foldr
        (fun u v => u + 2 ^ 32 * v) 0)).part 32 j = some z := by
  apply congrArg some
  apply bits_pack
  · intro u hu
    obtain ⟨⟨e,i⟩,_,rfl⟩ := List.mem_map.mp hu
    exact Nat.mod_lt _ (by decide)
  · simp [ho]; exact hz

/-- Read one output cell, including which CTA supplies B and which copy of its scales is used. -/
theorem Packed.cell {xa x₀ x₁ ya yb w : Val} {prev : Option Val} (unit' : Packed xa x₀ x₁ ya yb prev w)
    {a c : Nat} (ha : a < 128) (hc : c < 256) {A B : Nat → Nat} {U V x z : Nat}
    (rowA : ∀ κ < 64, xa.part 4 (64 * a + κ) = some (A κ)) (rowB : ∀ κ < 64, (if c / 128 = 0 then x₀ else x₁).part 4 (64 * (c % 128) + κ) = some (B κ))
    (scaleA : ya.part 32 a = some U) (scaleB : yb.part 32 (256 * (a / 32) + c) = some V)
    (acc : (prev.elim (some 0) (·.part 32 (256 * a + c))) = some x)
    (sum : Numerics.dot scaledKey gst ((List.range 4).map fun κ => bits U (8 * κ) 8) ((List.range 4).map fun κ => bits V (8 * κ) 8)
      ⟨(List.range 64).map A,operand_length⟩ ⟨(List.range 64).map B,operand_length⟩ x = some z) :
    w.part 32 (256 * a + c) = some z := by
  obtain ⟨dst,left,right,sa,sb,h,pick,θ',path',rfl⟩ := unit'
  let op := product dst left right sa sb prev.isSome
  obtain ⟨θ,path,same⟩ := arith_dot dst left right sa sb prev.isSome
  obtain rfl := Option.some.inj (path.symm.trans path')
  have small : x < 2^32 := by
    cases prev with
    | none => cases acc; decide
    | some y =>
      cases y <;> simp [Val.part] at acc
      subst x
      exact Nat.mod_lt _ (by decide)
  apply packed_cell h pick (dot_lt (.inl rfl) small sum)
  have codes (w : Nat) : op.codes w = (List.range 4).map fun κ => bits w (8 * κ) 8 := by
    change (List.range (MmaKind.mxf4nvf4.k / MmaKind.mxf4nvf4.block.getD 1)).map _ = _
    rw [shape.1,shape.2.2]; rfl
  have sk : op.kind.k = 64 := shape.1
  have sb' : op.kind.bits = 4 := shape.2.1
  have half : op.n / 2 = 128 := show 256 / 2 = 128 by decide
  have flag : op.accumulate = prev.isSome := rfl
  have col : c / 128 = 0 ∨ c / 128 = 1 := by omega
  refine (Mma.outs_scaled (x := op) (row := a) (col := c) (A := xa) (B := if c / 128 = 0 then x₀ else x₁) (a := A) (b := B)
    (c := x) (u := U) (w := V) (SA := ya) (SB := yb) (fun e => by rcases e with _|_|_ <;> rfl) rfl ⟨rfl,rfl⟩
    (Mma.cells_side rfl (show a < 256 / 2 from ha) hc) rfl ?_ (by rw [sk,sb']; exact rowA)
    (by rw [half,sk,sb']; exact rowB) ?_ ?_ ?_ scaleA (by rw [Nat.mul_comm] at scaleB; exact scaleB)).trans (congrArg some ?_)
  · rw [half]; rcases col with e | e <;> rw [e] <;> rfl
  · rw [flag]; cases prev <;> exact acc
  · rw [flag]; cases prev <;> rfl
  · rw [flag]; cases prev <;> rfl
  · rw [codes,codes]; exact (same _ _ _ _ _).trans sum

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.Packed.cell
