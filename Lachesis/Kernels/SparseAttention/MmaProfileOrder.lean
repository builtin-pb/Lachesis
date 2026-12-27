import Kernels.SparseAttention.MmaProfileEvents
import Kernels.SparseAttention.GeometrySources
import Kernels.SparseAttention.SoftFamily
import Kernels.SparseAttention.GeometryScore
import Kernels.SparseAttention.OutputAcc
import Kernels.SparseAttention.OutputResult

/-! # Order needed between the issuer and the four softmax warps

The ordinary issue and transfer events here use indices in the actual
runs. Only writers competing for the designated cell (or P vector)
matter. Pipeline order within the issuer is derived separately. -/

namespace Lachesis.SparseAttention.Mma
open Front Layout

variable {k : KLaunch} {d : KDecoded} {E : Type} {X : Exec (ids (Thread k) Nat Nat Loc) E}
    {runs : Thread k → List Rec} {t : Thread k} {r p I : Nat}
    {w : Profile t (runs t) r p I}

/-- Every competing writer of a cell precedes the source or follows the read. -/
def LastCell (X : Exec (ids (Thread k) Nat Nat Loc) E) (wr rd : E) (l : Loc) :=
  ∀ y, X.Writes y → X.In y l → ¬X.IsInit y → y ≠ wr → ¬X.SameUnit rd y →
    X.Cause y wr ∨ X.Cause rd y

def Seen (X : Exec (ids (Thread k) Nat Nat Loc) E) (wr rd : E) (l : Loc) :=
  X.Cause wr rd ∧ LastCell X wr rd l

def ToLoad (X : Exec (ids (Thread k) Nat Nat Loc) E) (cell : E → E → Loc → Prop) (wr : E)
    (t : Thread k) (n col : Nat) :=
  ∀ rd u v, X.ev u = .own t (t,n) 0 (.issue .tcLd) →
    X.ev rd = .unit u ⟨[.cell t.1 t.2 col],.read .weak (.feed .tmem) v⟩ →
    cell wr rd (.cell t.1 t.2 col)

def FromStore (X : Exec (ids (Thread k) Nat Nat Loc) E) (cell : E → E → Loc → Prop) (rd : E)
    (t : Thread k) (n col : Nat) :=
  ∀ wr u N, X.ev u = .own t (t,n) 0 (.issue .tcSt) →
    X.ev wr = .unit u ⟨[.cell t.1 t.2 col],.write .weak N⟩ →
    cell wr rd (.cell t.1 t.2 col)

def FromP (X : Exec (ids (Thread k) Nat Nat Loc) E) (vector : E → E → Prop) (rd : E)
    (t : Thread k) (n : Nat) :=
  ∀ wr fp N, X.ev wr = .own t (t,n) 0 (.acc ⟨fp,.write .weak N⟩) →
    vector wr rd

def Events.acc (M : Events X w) (j h e : Nat) :=
  (M.values j (e/256) 3).acc ((I+j)%3) (e/256) 3 (j != 0) h (e%256)

def Events.score (M : Events X w) (j b h l : Nat) :=
  (M.scores j 17).score ((I+j)%3) 17 b h l

def Events.result (M : Events X w) (j e : Nat) :=
  (M.values j (e/256) 3).write true

def Events.start (M : Events X w) (j e : Nat) :=
  (M.values j (e/256) 0).event 2

def cellCol (e : Nat) := 128*(e/256)+e%128

structure Pairs (M : Events X w) (F : Soft.Family k runs t.1 r I)
    (cell : E → E → Loc → Prop) (vector : E → E → Prop) : Prop where
  cp : ∀ j < tiles k r, ∀ i < 18, Between X ((M.copies i).event 1) ((M.scores j i).event 0)
  qk : ∀ j < tiles k r, ∀ i < 18, i ≠ 0 →
    Between X ((M.scores j (i-1)).write (i-1 != 0)) ((M.scores j i).event 2)
  pv : ∀ j < tiles k r, ∀ u < 2, ∀ i < 4, i ≠ 0 →
    Between X ((M.values j u (i-1)).write (j != 0 || i-1 != 0)) ((M.values j u i).event 2)
  score : ∀ j < tiles k r, ∀ b < 2, ∀ h < 64, ∀ l < 64,
    ToLoad X cell ((M.scores j 17).write true) (F.thread b h)
      (((F.lane b h).stage j).body.pos (4+l/32)) (400+l)
  publish : ∀ j < tiles k r, ∀ u < 2, ∀ h < 64, ∀ l < 64,
    FromP X vector ((M.values j u (l/16)).event 0) (F.thread (l/32) h)
      (((F.lane (l/32) h).stage j).send.pos (Soft.oldPV j+1+(l%32)/8))
  keep : ∀ j < tiles k r, 0 < j → ∀ h < 64, ∀ e < 512,
    let b := e/128%2
    ((F.lane b h).stage j).tile.moves = false →
    cell (M.result (j-1) e) (M.start j e) (.cell t.1 (h+64*b) (cellCol e))
  scale : ∀ j < tiles k r, 0 < j → ∀ b < 2, ∀ h < 64,
    let s := (F.lane b h).stage j
    s.tile.moves = true → ∀ e < 512, e/128%2 = b →
    let off := Soft.oldPV j+6+5*(cellCol e/32)
    ToLoad X cell (M.result (j-1) e) (F.thread b h) (s.send.pos off) (cellCol e) ∧
      FromStore X cell (M.start j e) (F.thread b h) (s.send.pos (off+3)) (cellCol e)
  output : ∀ b < 2, ∀ h < 64,
    let y := F.lane b h
    y.last.live = true → ∀ a < 4, ∀ z < 64,
    ToLoad X cell (M.result (tiles k r-1) (64*Output.strip b a+z)) (F.thread b h)
      (y.output.pos (3+a*Output.period (F.thread b h) y.last.live)) (64*a+z)

abbrev Paired (M : Events X w) (F : Soft.Family k runs t.1 r I) :=
  Pairs M F (Seen X) (fun wr rd => X.Cause wr rd ∧ Between X wr rd)

end Lachesis.SparseAttention.Mma
