import Proofs.Snapshot.Fp4Gemm.HandleWorlds
import Proofs.Snapshot.Fp4Gemm.HandleMiss

/-! # What the tables of worlds are checked for

Each is closed, and at each of its lines an instruction that writes shared memory writes beside the word: its address, a number
in every world and for every thread of the kind, says so. A loader's lines past its gate have no store of its own. -/
namespace Lachesis.Fp4
open Front Static Project
open Flow (Term Valuation State)

/-- The numbers the terms of the tables stand for. -/
def index' (tid : Nat) : Valuation := fun | 0 => tid | 1 => tid / 32 | _ => 0

/-- An address of the pair's arrays beside the word; through a CTA's own window, one of its staging area. -/
def fine (r : Role) (w : Win) (len n : Nat) : Bool :=
  let q := n / 16777216; let o := n % 16777216
  1024 ≤ o && clear (o - 1024) len && (w == .cluster && decide (q < 2) || w == .sp .shared && q == r.rank && decide (2048 ≤ o ∧ o + len ≤ 34816))

def Role.tids (r : Role) : List Nat := if r.w = 0 then List.range 32 else if r.w = 1 then List.range' 32 96 else List.range' 128 32

/-- A line's writes miss the word in a world. -/
def Role.misses (r : Role) (l : Flow.Line) (w : World) : Bool :=
  match aims l.2 with
  | some (win,a,len) => match Flow.read id (r.rank * PTX.ctaSharedWindow) (initial w) a with
    | some (some t) => r.tids.all fun tid => fine r win len (t.eval (index' tid))
    | _ => false
  | none => false

/-- A loader's: no store, no allocation, and not at barrier 2. -/
def calm : Instr Nat → Bool
  | .bar (.imm b) .. => b != 2
  | .bar .. => false
  | .arrive .. | .cpBulk .cluster (.sp .global) _ _ (.tile [_]) (some _) _ true => true
  | i => mute i

noncomputable def Role.passes (r : Role) : Bool :=
  lines (fun p l => (r.worlds p).isEmpty || if r.w = 5 then calm l.2 else mute l.2 || (r.worlds p).all (r.misses l)) 0 program.body

noncomputable def Role.sure (r : Role) : Bool :=
  closed r.setting program.body r.worlds && r.passes && (r.worlds r.gate).contains r.stands

theorem others_sure : ([⟨0,4,true⟩,⟨1,4,true⟩,⟨0,5,true⟩,⟨1,5,true⟩].all Role.sure) = true := by by_computation

end Lachesis.Fp4
