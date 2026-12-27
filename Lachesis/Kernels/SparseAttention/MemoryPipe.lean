import Kernels.SparseAttention.MemoryUnit
import Proofs.Kit.Matrix.Handoff

/-! # Pipelined Tensor Memory pairs in a partial execution -/

namespace Lachesis.SparseAttention.Memory.UnitOf
open Front Exec

variable {k : KLaunch} {d : KDecoded} {H : History k d} {s t : Thread k}
    {i j c h z : Nat} {e f : H.E} {a b : AsyncOp} {x y : Option AsyncOperand} {u v : Bool}

theorem ne (left : UnitOf H e s i a x u) (right : UnitOf H f t j b y v)
    (different : s ≠ t ∨ i ≠ j) : e ≠ f := by
  rintro rfl
  obtain ⟨_,he,ea⟩ := left.head
  obtain ⟨_,hf,eb⟩ := right.head
  obtain rfl := Option.some.inj (ea.symm.trans eb)
  cases he.symm.trans hf
  simp at different

theorem cause (left : UnitOf H e s i a x u) (right : UnitOf H f t j b y v)
    (different : s ≠ t ∨ i ≠ j) (hit : H.X.In e (.cell c h z)) (hit' : H.X.In f (.cell c h z))
    (nx : ∀ n, x ≠ some (.map n)) (ny : ∀ n, y ≠ some (.map n))
    (path : H.X.BaseCause e f) : H.X.Cause e f := by
  obtain ⟨_,_,ea⟩ := left.head
  obtain ⟨_,_,eb⟩ := right.head
  exact path.on_cell hit hit' (by rw [H.graph.space]; rfl) (left.ne right different)
    (by rw [left.operand]; exact nx) (by rw [right.operand]; exact ny)
    (unit_ne_texture ea) (unit_ne_texture eb)

theorem pipe (left : UnitOf H e t i a x u) (right : UnitOf H f t j b y v)
    (lt : i < j) (hit : H.X.In e (.cell c h z)) (hit' : H.X.In f (.cell c h z))
    (order : pipes (a,x) (b,y) = true) (nx : ∀ n, x ≠ some (.map n)) (ny : ∀ n, y ≠ some (.map n)) :
    H.X.Cause e f := by
  obtain ⟨g,hg,eg⟩ := left.head
  obtain ⟨l,hl,fl⟩ := right.head
  have h : H.X.Pipe e f :=
    ⟨g,l,a,b,⟨eg,by rw [asyncOp,hg]⟩,⟨fl,by rw [asyncOp,hl]⟩,
      H.po hg hl (.inl lt),by rw [left.operand,right.operand]; exact order,fun _ => ⟨_,hit,hit'⟩⟩
  exact left.cause right (.inr lt.ne) hit hit' nx ny h.toBase

end Lachesis.SparseAttention.Memory.UnitOf
#print axioms Lachesis.SparseAttention.Memory.UnitOf.pipe
