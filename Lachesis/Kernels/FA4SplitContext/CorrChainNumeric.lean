import Kernels.FA4SplitContext.CorrChainOrder
import Kernels.FA4SplitContext.MatrixCellGraph

/-! # The raw value of a complete accumulator read is numeric
The earlier product covers the whole rectangle. This excludes the
initial object and both allocator operations at every row, including
rows which the epilogue will discard. -/
namespace Lachesis.FA4SplitContext.Tile.Matrix
open Front Flow Exec
open Dispatch (Location)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {w e r z : H.E} {x row col n d : Nat}
  {op : Op H.E .unit} {l : Location} {P Q : ProductEvents H}

theorem coordinates (unit : H.X.ev e=.unit z ⟨cells x col n,op⟩)
    (hit : H.X.In e l) :
    ∃ row<128, ∃ d<n, l=(some 1,.cell x row (col+d)) := by
  rw [In,fp_unit unit] at hit
  obtain ⟨a,inside,rfl⟩ := List.mem_map.mp hit
  change a ∈ cells x col n at inside
  obtain ⟨l,region,rfl⟩ := List.mem_map.mp inside
  obtain ⟨i,hi,j,hj,rfl⟩ := mem_rectangle.mp region
  exact ⟨i,hi,j,hj,rfl⟩

theorem Accumulated.number (a : Accumulated H x col n Q) (F : Frame H)
    (L : Tensor.Lifetime H) (p : ProductAt H x col n P) (q : ProductAt H x col n Q)
    (po : H.X.po P.issue Q.issue) : ∃ m, H.X.rv Q.acc = .num m := by
  apply read_number a.reads
  intro w l source
  obtain ⟨wr,_,mem,hit⟩ := H.ok.wf.rf_wf _ _ _ source
  obtain ⟨i,hi,j,hj,rfl⟩ := coordinates a hit
  have prior := p.write_read q a po
  have output := p.written hi hj
  have input := a.read hi hj
  have first := output.cause input prior.reach (H.ok.base_ne prior)
  obtain ⟨fresh,body,_⟩ := output.only_unit input L p.writes a.pure first source
  cases ev : H.X.ev w with
  | init => exact (fresh ⟨_,_,ev⟩).elim
  | own => exact (body ⟨_,_,_,_,ev⟩).elim
  | unit => exact (Tensor.unit_cell F ev mem).1 wr

theorem Accumulated.bits_eq (a : Accumulated H x col n Q)
    (p : ProductAt H x col n P) (hr : row<128) (hd : d<n)
    (source : H.X.rf P.write (some 1,.cell x row (col+d)) Q.acc)
    {m : Nat} (input : H.X.rv Q.acc = .num m) :
    Lachesis.bits m (32*(n*row+d)) 32 = Lachesis.bits P.packed (32*(n*row+d)) 32 :=
  read_bits source input p.output (unit_get a hr hd) (unit_get p.stored hr hd)
    (by rw [cell_space];rfl)

end Lachesis.FA4SplitContext.Tile.Matrix
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Accumulated.number
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Accumulated.bits_eq
