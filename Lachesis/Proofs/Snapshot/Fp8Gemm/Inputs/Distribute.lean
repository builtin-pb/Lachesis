import Proofs.Snapshot.Fp8Gemm.Inputs.Box
import Proofs.Snapshot.Fp8Gemm.Iterations.Product
import Proofs.Snapshot.Shared.Project.Blocks

/-! # Find the transfer covering a swizzled matrix element -/
namespace Lachesis.Gemm.Inputs
open Front Project Flow Scheduler Reader Traffic Prologue Iterations

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {r : Fin 4} {l : Fin 32}
  {i j : Nat}

  {h : Host ℓ program a b c} {v : View h runs G} {win : Nat → Nat → Fin 32}
  {p : Fin 2} {s : Fin 8} {m : Nat} {e f q : E} {d : Input}

namespace Matrix

inductive Operand | A | B

def rows : Operand → Nat | .A => 128 | .B => 64

def word (s : Fin 8) (j : Fin 4) : Operand → Nat
  | .A => Mma.wordA s j
  | .B => Mma.wordB s j

/-- The pieces of an operand's tile. -/
def Operand.piece : Operand → Fin 2 → Input
  | .A => .A
  | .B => fun _ => .B

def first (d : Operand) (s : Fin 8) (j : Fin 4) : Nat := 1024 + (d.piece 0).offset s + 32*j.val

set_option maxHeartbeats 4000000 in
private theorem desc (d : Operand) (s : Fin 8) (j : Fin 4) :
    Desc.of (word s j d) = some ⟨first d s j,16,1024,0,128⟩ := by
  cases d <;> fin_cases s <;> fin_cases j <;> by_reduction

/-- A row of `A` lies in one of the tile's two halves, a row of `B` in its one piece. -/
private theorem piece (d : Operand) (r : Fin 4) (s : Fin 8) (j : Fin 4) {a row : Nat}
    (room : row < rows d) (eq : a/128 = first d s j/128 + row) :
    ∃ D : Box, D.receiver = r ∧ (∃ i, D.input = d.piece i) ∧ D.slot = s ∧
      ∃ o < 8192, a = 1024 + (D.start+o) := by
  have within (D : Box) (ok : 1024 + D.start ≤ a ∧ a < 1024 + D.start + 8192) :
      ∃ o < 8192, a = 1024 + (D.start+o) := ⟨a-(1024+D.start),by omega,by omega⟩
  cases d
  · change row < 128 at room
    refine ⟨⟨r,s,.A ⟨row/64,by omega⟩⟩,rfl,⟨_,rfl⟩,rfl,within _ ?_⟩
    simp only [Box.start,first,Operand.piece,Input.offset] at eq ⊢
    omega
  change row < 64 at room
  refine ⟨⟨r,s,.B⟩,rfl,⟨0,rfl⟩,rfl,within _ ?_⟩
  simp only [Box.start,first,Operand.piece,Input.offset] at eq ⊢
  omega

theorem division {env : Env Nat Loc} {side : Side Loc} {fp : List Loc} {l : Loc}
    (r : Fin 4) (s : Fin 8) (j : Fin 4) (d : Operand)
    (atRows : MatrixRows env .f8f6f4 side (word s j d) false (rows d) fp) (mem : l ∈ fp) :
    ∃ D : Box, D.receiver = r ∧ (∃ i, D.input = d.piece i) ∧ D.slot = s ∧
      ∃ o < 8192, ∃ w a, side.sh (env.window + (1024 + (D.start+o))) = some (w,a) ∧
        env.locate w 1 a = some l := by
  obtain ⟨row,hr,col,hc,b,hb,w,a,path,here⟩ := atRows.byte (desc d s j) mem
  change col < 32 at hc
  change b < 1 at hb
  have aligned : first d s j % 16 = 0 ∧ first d s j % 128 + 1 * col < 128 := by
    cases d <;> simp only [first,Operand.piece,Input.offset] <;> omega
  have block := row128 (first d s j) 16 0 1 row col b (.inl rfl) aligned.1 aligned.2 hb
  obtain ⟨D,recv,input,slot,o,lt,eq⟩ := piece d r s j hr block
  refine ⟨D,recv,input,slot,o,lt,w,a,?_,here⟩
  rw [← eq,← Nat.add_assoc]
  exact path

end Matrix

end Lachesis.Gemm.Inputs
