import Kernels.SparseAttention.GeometryReadEvent

/-! # One scalar input to a softmax warp from the last packed product -/

namespace Lachesis.SparseAttention.Layout
open Front

variable {k : KLaunch} {d : KDecoded} {E : Type}
  {X : Exec (ids (Thread k) Nat Nat Loc) E} {runs : Thread k → List Rec}
  {t : Thread k} {pc m addr z c l col idx expected : Nat}
  {ls fp : List Loc} {x : Tree.Item} {ok : Told → Pick → Prop}

/-- A reads-from obligation for one cell of a Tensor Memory load.
The single product event writes a large footprint. The ordering
obligation concerns just this one cell of it. -/
def Supplied (X : Exec (ids (Thread k) Nat Nat Loc) E) (rd : E) (cell : Loc)
    (fp : List Loc) (idx expected : Nat) : Prop :=
  ∃ wr u N, X.ev wr = .unit u ⟨fp,.write .weak N⟩ ∧ bits N (32*idx) 32 = expected ∧
    X.Cause wr rd ∧ ∀ y, X.Writes y → X.In y cell → ¬X.IsInit y → y ≠ wr → ¬X.SameUnit rd y →
      X.Cause y wr ∨ X.Cause rd y

/-- Relate the trace item and one of its reads to the proposed feeding
product, by the actual issue and unit events. -/
def Feed (X : Exec (ids (Thread k) Nat Nat Loc) E) (runs : Thread k → List Rec)
    (t : Thread k) (x : Tree.Item) (z : Nat) (cell : Loc)
    (fp : List Loc) (idx expected : Nat) : Prop :=
  ∃ n, (runs t)[n]? = some x.recd ∧
    ∀ rd u, X.ev u = .own t (t,n) 0 (.issue .tcLd) →
      X.ev rd = .unit u ⟨[cell],.read .weak (.feed .tmem) (x.told.unit 0 z)⟩ →
      Supplied X rd cell fp idx expected

theorem Feed.word (supply : Feed X runs t x z (.cell c l col) fp idx expected)
    (exe : (k.prog d).Executes runs X) (ha : X.Admitted)
    (effect : (Tree.tcRead t pc addr ls ok).effect m x.told x.pick x.recd)
    (cell : ls[z]? = some (.cell c l col)) (pos : fp[idx]? = some (.cell c l col)) :
    (x.told.unit 0 z).loaded 4 (x.pick.num z) = expected := by
  obtain ⟨_,hr,src⟩ := supply
  obtain ⟨rd,u,issue,read⟩ := read_event exe hr effect cell
  obtain ⟨wr,_,_,write,eq,causal,last⟩ := src rd u issue read
  have space : X.space = d.V.spaceOf := by rw [exe.space]; rfl
  exact (cell_from ha space read write pos causal last _).trans eq

end Lachesis.SparseAttention.Layout
