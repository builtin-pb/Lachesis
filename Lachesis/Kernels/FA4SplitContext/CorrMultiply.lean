import Kernels.FA4SplitContext.CorrTensorCells
import Kernels.FA4SplitContext.CombineChoice
import Proofs.Kit.AluTotal

/-! # The eight packed multiplies of an accumulator slice
Each multiply receives two consecutive cells and two copies of the
same row factor. All PTX choices, including either lane's NaN encoding,
are retained in the store. -/
namespace Lachesis.FA4SplitContext.Corr.Fix
open Front Flow Prepare
open Lachesis.Float (f32)
variable {L : Type} {line : Nat → Flow.Line} {N W : Nat} {e : Env Reg L} {pc m n : Nat} {b : Regs} {tail : List (Entry L)}

def pair (x y : Nat) := (AluOp.pack 32).apply [x,y]
def product (v : Nat → Nat) (f j z : Nat) : Prop :=
  (AluOp.flt .mul f32 2 .rn false false).gives [pair (v (2*j)) (v (2*j+1)),pair f f] z

def unpack (z : Nat) := [bits z 0 32,bits z 32 32]

def rescaled (e : Env Reg L) (pc addr : Nat) (ls : List L) (v : Nat → Nat) (f : Nat) : Entry L where
  pc := pc
  shape m r := ∃ zs : List Nat, List.Forall₂ (product v f) (List.range 8) zs ∧
    (tcWrite e pc addr ls (zs.flatMap unpack)).shape m r
  reply := (tcWrite e pc addr ls []).reply
  meets := 1

theorem mulTotal (xs : List Nat) :
    ∃ z, (AluOp.flt .mul f32 2 .rn false false).gives xs z :=
  AluOp.gives_total _ (by decide) _

theorem rescale_store (text : OfText e line N W) {xs : List (Src Reg)} {addr : Nat}
    {src : Src Reg} {v : Nat → Nat} {f : Nat} {ls : List L}
    {z0 z1 z2 z3 z4 z5 z6 z7 : Nat}
    (hp : Nat.blt pc N = true) (hc : line pc = (none,.tcSt .s32x32b false src 0 0 xs))
    (operand : opd W b src = some addr) (bound : addr < 2^32)
    (cells : e.tcCells .s32x32b false xs.length addr 0 = some ls)
    (p0 : product v f 0 z0) (p1 : product v f 1 z1) (p2 : product v f 2 z2) (p3 : product v f 3 z3)
    (p4 : product v f 4 z4) (p5 : product v f 5 z5) (p6 : product v f 6 z6) (p7 : product v f 7 z7)
    (values : vals W b xs = some ([z0,z1,z2,z3,z4,z5,z6,z7].flatMap unpack))
    (next : Walk e n (pc+1) (m+1) b tail) :
    Walk e (n+1) pc m b (rescaled e pc addr ls v f :: tail) := by
  let zs := [z0,z1,z2,z3,z4,z5,z6,z7]
  have ok : List.Forall₂ (product v f) (List.range 8) zs :=
    .cons p0 (.cons p1 (.cons p2 (.cons p3 (.cons p4 (.cons p5 (.cons p6 (.cons p7 .nil)))))))
  exact Combine.enlarge (x:=tcWrite e pc addr ls (zs.flatMap unpack))
    (fun _ _ step => ⟨zs,ok,step⟩) rfl rfl (tcSt text hp hc operand bound cells values next)

end Lachesis.FA4SplitContext.Corr.Fix

#print axioms Lachesis.FA4SplitContext.Corr.Fix.rescale_store
