import Proofs.FA4.Matrix.Block

/-!
# Which operations share a cell

The column determines the half-tile, and whether the accumulator occupies S or O. Only the S half can also be a PV's A operand. The lane of every load or store is fixed by the row and by these same two column tests.
-/

namespace Lachesis.FA4.Matrix

open Lachesis.Front

variable {ℓ : KLaunch} {runs : Thread ℓ → List (StepOut Loc)} {f : Profile ℓ runs}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t : Thread ℓ} {p : Point} {e i : E} {c row col : Nat}

def baseCol (isO : Bool) (g : Nat) : Nat := if isO then 256+128*g else 128*g

def output (col : Nat) : Bool := decide (256 ≤ col)
def half (col : Nat) : Nat := col/128%2

def LaneOp.output : LaneOp → Bool
  | .score | .pack => false
  | _ => true

def LaneOp.write : LaneOp → Bool
  | .pack | .rescaleSt => true
  | _ => false

def LaneOp.issue (op : LaneOp) : AsyncOp := if op.write then .tcSt else .tcLd

structure Engine (f : Profile ℓ runs) (c : Nat) (t : Thread ℓ) : Prop where
  cta : t.1.val = c
  warp : t.2.val/32 = 12
  wins : f.wins t

theorem Engine.eq {u : Thread ℓ} (ht : Engine f c t) (hu : Engine f c u) : t = u :=
  f.winner ht.wins hu.wins (Fin.ext (ht.cta.trans hu.cta.symm)) (ht.warp.trans hu.warp.symm)

section

variable (f : Profile ℓ runs) (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) (t : Thread ℓ) (i e : E)
  (b : Block ℓ c) (isO : Bool) (j : Nat)

/-- Reading C or writing D. The two accesses of an accumulating multiply share their issue. -/
structure Acc : Prop where
  engine : Engine f c t
  piece : j < 8
  point : Protocol.At f G t (b.mul isO j) 0 i
  issue : G.Issued e i (.mma (baseCol isO b.g) (128,128))
  operand : G.operand? e = none ∨ G.operand? e = some .acc ∧ (j ≠ 0 ∨ isO = true ∧ b.z ≠ 0)

/-- Reading P from the upper half of S. -/
structure Feed (col : Nat) : Prop where
  engine : Engine f c t
  piece : j < 8
  point : Protocol.At f G t (b.mul true j) 0 i
  issue : G.Issued e i (.mma (baseCol true b.g) (128,128))
  operand : G.operand? e = some .tmem
  cols : 64+128*b.g+8*j ≤ col ∧ col < 64+128*b.g+8*j+8

/-- One lane reading or writing a cell. -/
structure Move (op : LaneOp) (row col : Nat) : Prop where
  cta : t.1.val = c
  lane : t.2.val%128 = row
  valid : Lane.valid ⟨op,b.g,j⟩ (keys ℓ) t.2 b.z
  transfer : transferAt ℓ t (b.lane op j)
  point : Protocol.At f G t (b.lane op j) 0 i
  issue : G.Issued e i op.issue
  operand : G.operand? e = if op.write then none else some .tmem
  cols : let a : Lane := ⟨op,b.g,j⟩; a.col ≤ col ∧ col < a.col + a.n

end

def Cell (f : Profile ℓ runs) (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) (t : Thread ℓ) (i e : E)
    (c row col : Nat) : Prop :=
  row < 128 ∧ col < 512 ∧ ∃ b : Block ℓ c, b.g = half col ∧
    ((∃ j, Acc f G t i e b (output col) j) ∨
     (output col = false ∧ ∃ j, Feed f G t i e b j col) ∨
     ∃ j, ∃ op : LaneOp, op.output = output col ∧ Move f G t i e b j op row col)

theorem Touch.reads_some (h : Touch f G t p i e) (hr : G.Reads e) : G.operand? e ≠ none := by
  obtain ⟨_,he,hb⟩ := h.2
  rcases hb with ⟨-,-,⟨_,_,_,-,rfl⟩ | ⟨_,rfl⟩⟩ | ⟨-,-,_, -, hb⟩
  · simp [Exec.operand?,Exec.acc?,he,Op.operand?]
  · simp [Exec.Reads,Exec.acc?,he,Op.reads] at hr
  · split at hb <;> obtain ⟨_,rfl⟩ := hb
    · simp [Exec.Reads,Exec.acc?,he,Op.reads] at hr
    · simp [Exec.operand?,Exec.acc?,he,Op.operand?]

theorem Move.owner {b : Block ℓ c} {j : Nat} {op : LaneOp} (h : Move f G t i e b j op row col) :
    t.2.val = 128 * (if op.output then 2 else b.g) + row := by
  have hv := h.valid
  have hr := h.lane
  cases op <;> simp [Lane.valid, LaneOp.output] at hv ⊢ <;> omega

theorem dest_interval {isO : Bool} {g : Nat} (hg : g < 2) :
    baseCol isO g ≤ col ∧ col < baseCol isO g+128 ↔
      col < 512 ∧ output col = isO ∧ g = half col := by
  cases isO <;> simp [baseCol,output,half] <;> omega

theorem Lane.interval {a : Lane} {z j : Nat}
    (hv : a.valid (keys ℓ) t.2 z) (hj : j < a.n) :
    baseCol a.op.output a.half ≤ a.col+j ∧ a.col+j < baseCol a.op.output a.half + 128 := by
  obtain ⟨op,g,k⟩ := a
  cases op <;> simp [Lane.valid, Lane.n, Lane.col, LaneOp.output,baseCol] at hv hj ⊢ <;> omega

end Lachesis.FA4.Matrix
