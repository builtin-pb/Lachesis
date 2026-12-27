import Kernels.SparseAttention.GeometryEvent
import Kernels.SparseAttention.GeometryPacked
import Proofs.Kit.Matrix.Handoff
import Proofs.Kit.One

/-! # Tensor Memory pipeline order in the issuing lane

Two products that share a destination and shape are ordered on that
destination. For a Q copy and a QK product the addressed cell itself
witnesses the required overlap. -/

namespace Lachesis.SparseAttention.Layout
open Front

variable {k : KLaunch} {d : KDecoded} {E : Type} {X : Exec (ids (Thread k) Nat Nat Loc) E}
    {runs : Thread k → List Rec} {t : Thread k} {m n c r z : Nat}
    {wr rd u v : E} {fp ls : List Loc} {N : Nat} {V : Val}

theorem pipeline {x y : AsyncOp} {a b : Op E .unit}
    (exe : (k.prog d).Executes runs X) (lt : m < n)
    (first : X.ev u = .own t (t,m) 0 (.issue x)) (second : X.ev v = .own t (t,n) 0 (.issue y))
    (left : X.ev wr = .unit u ⟨fp,a⟩) (right : X.ev rd = .unit v ⟨ls,b⟩)
    (cell : Loc.cell c r z ∈ fp) (hit : Loc.cell c r z ∈ ls)
    (order : Exec.pipes (x,a.operand?) (y,b.operand?) = true)
    (na : ∀ j, a.operand? ≠ some (.map j)) (nb : ∀ j, b.operand? ≠ some (.map j)) :
    X.Cause wr rd := by
  have xa : X.issueOf wr = some u := by rw [Exec.issueOf,left]
  have xb : X.issueOf rd = some v := by rw [Exec.issueOf,right]
  have oa : X.operand? wr = a.operand? := by rw [Exec.operand?,Exec.acc?,left]; rfl
  have ob : X.operand? rd = b.operand? := by rw [Exec.operand?,Exec.acc?,right]; rfl
  have ha : X.In wr (.cell c r z) := by rw [Exec.In,Exec.fp,left]; exact cell
  have hb : X.In rd (.cell c r z) := by rw [Exec.In,Exec.fp,right]; exact hit
  have ne : wr ≠ rd := by
    rintro rfl
    obtain rfl := Option.some.inj (xa.symm.trans xb)
    rw [first] at second
    cases second
    omega
  have pipe : X.Pipe wr rd := by
    obtain ⟨_,_,_,_,ro,_⟩ := exe
    exact ⟨u,v,x,y,⟨xa,by rw [Exec.asyncOp,first]⟩,⟨xb,by rw [Exec.asyncOp,second]⟩,
      Prog.po_own ro first second (.inl lt),by rw [oa,ob]; exact order,fun _ => ⟨_,ha,hb⟩⟩
  exact pipe.toBase.on_cell ha hb (by rw [exe.space]; rfl) ne
    (by rw [oa]; exact na) (by rw [ob]; exact nb)
    (Exec.unit_ne_texture xa) (Exec.unit_ne_texture xb)

/-- Consecutive products of the same shape at the same D. -/
theorem product_seed {addr rows cols idx : Nat}
    (exe : (k.prog d).Executes runs X) (lt : m < n)
    (first : X.ev u = .own t (t,m) 0 (.issue (.mma addr (rows,cols) true)))
    (second : X.ev v = .own t (t,n) 0 (.issue (.mma addr (rows,cols) true)))
    (write : X.ev wr = .unit u ⟨fp,.write .weak N⟩)
    (read : X.ev rd = .unit v ⟨fp,.read .weak (.feed .acc) V⟩)
    (cell : Loc.cell c r z ∈ fp)
    (last : ∀ y, X.Writes y → X.In y (.cell c r z) → ¬X.IsInit y → y ≠ wr → ¬X.SameUnit rd y →
      X.Cause y wr ∨ X.Cause rd y) :
    Supplied X rd (.cell c r z) fp idx (bits N (32*idx) 32) := by
  exact ⟨wr,u,N,write,rfl,pipeline exe lt first second write read cell cell
    (by simp [Exec.pipes,Op.operand?]) (by intro; nofun) (by intro; nofun),last⟩

end Lachesis.SparseAttention.Layout
