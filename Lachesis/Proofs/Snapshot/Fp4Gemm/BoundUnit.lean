import Proofs.Snapshot.Fp4Gemm.SumsUnits
import Proofs.Snapshot.Fp4Gemm.Static.BlockScaled
import Proofs.Snapshot.Fp4Gemm.Static.Multiplied

/-! # What number a multiply writes

An element of a multiply's result is the tensor cores' block-scaled dot product (`Numerics.dot` on the measured path) of the 64
numbers read of its row of `A`, the 64 of its row of `B`, their factors, and the element of the running sum it adds to. The values
are those of the unit's own accesses (`Summing`). -/
namespace Lachesis.Fp4.Numeric
open Front Static Project Warp Protocol Exec
open Flow (Term Valuation State Took)
open Cells
open Lachesis.Numerics (operand_length scaledKey gst)

variable {ℓ : KLaunch} {E : Type} {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {v : View ℓ runs G} {wins : Thread ℓ → Bool} {T : Tale v (fun t => (runs t).length) wins} {t : Thread ℓ}
  {i j k m n q : Nat} {r : StepOut Loc}

/-- A path that is `scaledKey`'s, whatever way its number of terms is written. -/
theorem of_path {k : Nat} (hk : k = 64) {o : Option (List Nat → List Nat → (a b : {xs : List Nat // xs.length = k}) → Nat → Option Nat)}
    (path : HEq o (some (Numerics.dot scaledKey gst))) :
    ∃ f, o = some f ∧ ∀ (U V : List Nat) (A B : Nat → Nat) (x : Nat), f U V ⟨(List.range k).map A,operand_length⟩ ⟨(List.range k).map B,operand_length⟩ x =
      Numerics.dot scaledKey gst U V ⟨(List.range 64).map A,operand_length⟩ ⟨(List.range 64).map B,operand_length⟩ x := by
  subst hk; cases path; exact ⟨_,rfl,fun _ _ _ _ _ => rfl⟩

theorem shape : MmaKind.mxf4nvf4.k = 64 ∧ MmaKind.mxf4nvf4.bits = 4 ∧ MmaKind.mxf4nvf4.block = some 16 := by decide

theorem arith_dot (s i j k : Nat) : ∃ f, (multiplied s i j k).arith Env.b300 = some f ∧ ∀ (U V : List Nat) (A B : Nat → Nat) (x : Nat),
    f U V ⟨(List.range (multiplied s i j k).kind.k).map A,operand_length⟩ ⟨(List.range (multiplied s i j k).kind.k).map B,operand_length⟩ x =
      Numerics.dot scaledKey gst U V ⟨(List.range 64).map A,operand_length⟩ ⟨(List.range 64).map B,operand_length⟩ x := by
  refine of_path (k := MmaKind.mxf4nvf4.k) shape.1 ?_
  dsimp [Mma.arith,multiplied,product]
  rw [shape.1]
  rfl

/-- **An element that a multiply writes.** -/
theorem element_written {xa x₀ x₁ ya yb : Val} {w : Nat} {ys : List Val} (unit' : Summing t i j k q r xa x₀ x₁ ya yb w ys) {a c : Nat}
    (ha : a < 128) (hc : c < 256) {A B : Nat → Nat} {U V x z : Nat}
    (rowA : ∀ κ < 64, xa.part 4 (64 * a + κ) = some (A κ)) (rowB : ∀ κ < 64, (if c / 128 = 0 then x₀ else x₁).part 4 (64 * (c % 128) + κ) = some (B κ))
    (scaleA : ya.part 32 a = some U) (scaleB : yb.part 32 (256 * (a / 32) + c) = some V)
    (acc : if first j k = 3 then x = 0 else ∃ y, ys = [y] ∧ y.part 32 (256 * a + c) = some x)
    (sum : Numerics.dot scaledKey gst ((List.range 4).map fun κ => bits U (8 * κ) 8) ((List.range 4).map fun κ => bits V (8 * κ) 8)
      ⟨(List.range 64).map A,operand_length⟩ ⟨(List.range 64).map B,operand_length⟩ x = some z) :
    (Val.num w).part 32 (256 * a + c) = some z := by
  obtain ⟨θ',path',made⟩ := unit'.made
  obtain ⟨θ,path,same⟩ := arith_dot ((i * steps ℓ + k) % 5) i j k
  obtain rfl := Option.some.inj (path.symm.trans path')
  refine made ?_
  have codes (w : Nat) : (multiplied ((i * steps ℓ + k) % 5) i j k).codes w = (List.range 4).map fun κ => bits w (8 * κ) 8 := by
    change (List.range (MmaKind.mxf4nvf4.k / MmaKind.mxf4nvf4.block.getD 1)).map _ = _
    rw [shape.1,shape.2.2]; rfl
  obtain ⟨sk,sb,half,flag⟩ : (multiplied ((i * steps ℓ + k) % 5) i j k).kind.k = 64 ∧ (multiplied ((i * steps ℓ + k) % 5) i j k).kind.bits = 4 ∧
      (multiplied ((i * steps ℓ + k) % 5) i j k).n / 2 = 128 ∧ (multiplied ((i * steps ℓ + k) % 5) i j k).accumulate = decide (first j k = 4) :=
    ⟨shape.1,shape.2.1,show 256 / 2 = 128 by decide,rfl⟩
  have col : c / 128 = 0 ∨ c / 128 = 1 := by omega
  refine (Mma.outs_scaled (x := multiplied ((i * steps ℓ + k) % 5) i j k) (row := a) (col := c) (A := xa) (B := if c / 128 = 0 then x₀ else x₁) (a := A) (b := B)
    (c := x) (u := U) (w := V) (SA := ya) (SB := yb) (fun e => by rcases e with _|_|_ <;> rfl) rfl ⟨rfl,rfl⟩ (Mma.cells_side rfl (show a < 256 / 2 from ha) hc) rfl ?_ (by rw [sk,sb]; exact rowA)
    (by rw [half,sk,sb]; exact rowB) ?_ ?_ ?_ scaleA (by rw [Nat.mul_comm] at scaleB; exact scaleB)).trans (congrArg some ?_)
  · rw [half]; rcases col with e | e <;> rw [e] <;> rfl
  · rw [flag]
    rcases unit'.adds with ⟨rfl,e⟩ | ⟨e,y,rfl⟩ <;> rw [e] at acc ⊢
    · exact congrArg some acc.symm
    · obtain ⟨_,e,part⟩ := acc; cases e; exact part
  · rw [flag]; rcases unit'.adds with ⟨rfl,e⟩ | ⟨e,y,rfl⟩ <;> rw [e] <;> rfl
  · rw [flag]; rcases unit'.adds with ⟨rfl,e⟩ | ⟨e,y,rfl⟩ <;> rw [e] <;> rfl
  · rw [codes,codes]; exact (same _ _ _ _ _).trans sum

end Lachesis.Fp4.Numeric
