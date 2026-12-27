import Kernels.SparseAttention.GeometryPipeline

/-! # Continuing a packed product in the next instruction
Shape and base are fixed within each chain. The issuing lane's
program order suffices between the two unit events. -/

namespace Lachesis.SparseAttention.Layout
open Front

variable {k : KLaunch} {d : KDecoded} {E : Type} {X : Exec (ids (Thread k) Nat Nat Loc) E}
    {runs : Thread k → List Rec} {t : Thread k} {u v wr rd : E} {V : Val}
    {m n c addr cols N : Nat}

theorem Issue.argA (p : Issue E) (a : Bool) : (p.args a)[0]? = some (p.item.told.unit 0 0) := by
  cases a <;> rfl

theorem Issue.argB (p : Issue E) (a : Bool) : (p.args a)[1]? = some (p.item.told.unit 0 1) := by
  cases a <;> rfl

theorem Issue.argC (p : Issue E) {a : Bool} (yes : a = true) :
    (p.args a)[2]? = some (p.item.told.unit 0 2) := by rw [yes]; rfl

def Between (X : Exec (ids (Thread k) Nat Nat Loc) E) (wr rd : E) :=
  ∀ w, X.Writes w → ¬X.IsInit w → X.Overlap w wr → w ≠ wr → ¬X.SameUnit rd w → X.Cause w wr ∨ X.Cause rd w

theorem continued (exe : (k.prog d).Executes runs X) (ha : X.Admitted) (lt : m < n)
    (first : X.ev u = .own t (t,m) 0 (.issue (.mma addr (64,cols) true)))
    (second : X.ev v = .own t (t,n) 0 (.issue (.mma addr (64,cols) true)))
    (write : X.ev wr = .unit u ⟨dst c addr cols,.write .weak N⟩)
    (read : X.ev rd = .unit v ⟨dst c addr cols,.read .weak (.feed .acc) V⟩)
    (last : Between X wr rd) :
    ∃ R, V = .num R ∧ ∀ h < 64, ∀ z < cols, bits R (32*(cols*h+z)) 32 = bits N (32*(cols*h+z)) 32 := by
  refine accumulator ha (d := d) (by rw [exe.space]; rfl) read ?_
  intro h hh z hz
  have cell := List.mem_of_getElem? (dst_at (c := c) (a := addr) hh hz)
  refine .inl (product_seed exe lt first second write read cell ?_)
  intro y hw hy hn ne
  exact last y hw hn ⟨_,hy,by rw [Exec.In,Exec.fp,write]; exact cell⟩ ne

end Lachesis.SparseAttention.Layout
