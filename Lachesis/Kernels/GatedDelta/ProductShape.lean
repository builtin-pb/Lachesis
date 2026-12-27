import Kernels.GatedDelta.Code
import Proofs.Kit.Matrix.Cells

/-! # One 16-term tensor core product

The two issuers use three layouts. The 64-row product of two shared
tiles writes only the low 16 lanes in each 32-lane group. The other
two use an A in Tensor Memory, with the last reading a transposed B.
Offsets of shared panels are relative to dynamic shared memory.
-/

namespace Lachesis.GatedDelta
open Front

inductive Shape | square | tall | update
  deriving DecidableEq

def Shape.id : Shape → IDesc
  | .square => ⟨1,1,1,false,false,64,64,false⟩
  | .tall => ⟨1,1,1,false,false,64,128,false⟩
  | .update => ⟨1,1,1,false,true,128,128,false⟩

def Shape.code : Shape → Nat
  | .square => 68158608 | .tall => 135267472 | .update => 136381584

theorem Shape.decode (s : Shape) : IDesc.of s.code = some s.id := by cases s <;> rfl

structure Slice where
  shape : Shape
  dst : Nat
  left : Nat
  right : Nat
  acc : Bool
  deriving DecidableEq

namespace Slice

def encoded (tr : Bool) (o : Nat) :=
  (if tr then 4611756662083026944 else 4611756662049538048) + adr o / 16

def desc (tr : Bool) (o : Nat) : Desc :=
  ⟨adr o, if tr then 8192 else 16, 1024, 0, 128⟩

private theorem decode_fields {x start leading : Nat}
    (h : bits x 14 2 = 0 ∧ bits x 30 2 = 0 ∧ bits x 46 3 = 1 ∧ bits x 52 9 = 0 ∧
      bits x 61 3 = 2 ∧ 16 * bits x 0 14 = start ∧ 16 * bits x 16 14 = leading ∧
      16 * bits x 32 14 = 1024 ∧ bits x 49 3 = 0) :
    Desc.of x = some ⟨start,leading,1024,0,128⟩ := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := h
  simp only [Desc.of,h0,h1,h2,h3,h4,h5,h6,h7,h8]
  rfl

theorem decode (tr : Bool) {o : Nat} (align : o % 16 = 0) (bound : o ≤ smBytes) :
    Desc.of (encoded tr o) = some (desc tr o) := by
  apply decode_fields
  unfold bits encoded adr
  unfold smBytes at bound
  cases tr <;> simp only [Bool.false_eq_true,↓reduceIte] <;> omega

variable (x : Slice)

def fromTensor := x.shape != .square
def a := if x.fromTensor then x.left else encoded false x.left
def b := encoded x.shape.id.transB x.right

def op : Mma :=
  { toIDesc := x.shape.id, kind := .f16, aTmem := x.fromTensor, d := x.dst,
    a := x.a, b := x.b, accumulate := x.acc, masks := [0,0,0,0] }

def Fits : Prop :=
  x.dst + x.shape.id.n ≤ 512 ∧
  (if x.fromTensor then x.left + 8 ≤ 512 else x.left % 16 = 0 ∧ x.left + 8192 ≤ smBytes) ∧
  x.right % 16 = 0 ∧ x.right + (if x.shape.id.transB then 10240 else 8192) ≤ smBytes

instance : Decidable x.Fits := by unfold Fits; infer_instance

def dCells (c : Nat) :=
  (List.range x.shape.id.m).flatMap fun r =>
    (List.range x.shape.id.n).map fun j => Loc.cell c (x.op.dRow r) (x.dst+j)

def shCells (c base : Nat) (tr : Bool) :=
  (List.range (if tr then 128 else 64)).flatMap fun r =>
    (List.range 16).flatMap fun j => (List.range 2).map fun i =>
      sm c ((desc tr base).address tr 2 r j + i - 1024)

def aCells (c : Nat) := if x.fromTensor then rectangle c x.left 128 8 else shCells c x.left false
def bCells (c : Nat) := shCells c x.right x.shape.id.transB

def reads (c : Nat) : List (List Loc × AsyncOperand) :=
  [(x.aCells c, if x.fromTensor then .tmem else .src),(x.bCells c, .src)] ++
    if x.acc then [(x.dCells c, .acc)] else []

open Lachesis.Float (bf16 f32)
def key : Numerics.Key :=
  { instr := .tc, a := bf16, b := bf16, d := f32, k := MmaKind.f16.k, arch := Env.b300 }

theorem arithmetic : x.op.arith Env.b300 = some (Numerics.dot key Numerics.blackwell) := by
  obtain ⟨kind,_,_,_,_⟩ := x
  cases kind <;> unfold Mma.arith <;> simp only [op,key,Shape.id] <;> rfl

def words (c : Nat) (u : Told) (v : Pick) : List Nat :=
  let vs := (List.range (x.reads c).length).map (u.unit 0)
  (x.op.outs (Numerics.dot key Numerics.blackwell) vs 1 0).zipIdx.map fun (e,i) =>
    e.getD (v.num (Nat.pair 0 i)) % 2^32

def record (c : Nat) (u : Told) (v : Pick) : Rec :=
  let loads := (x.reads c).zipIdx.map fun ((fp,op),j) =>
    (⟨fp,.read .weak (.feed op) (u.unit 0 j)⟩ : Access Loc Nat .unit)
  let z := (x.words c u v).foldr (fun w acc => w + 2^32*acc) 0
  ⟨[[.issue (.mma x.dst (x.shape.id.m,x.shape.id.n))]], [loads ++ [⟨x.dCells c,.write .weak z⟩]]⟩

end Slice
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Slice.arithmetic
