import Kernels.FA4SplitContext.CorrChainSource

/-! # Reading a packed product at the lane's cell
The unit writes row-major words. A lane's independent transfers each
have a one-element footprint, so the same cell has index zero there. -/
namespace Lachesis.FA4SplitContext.Tile.Matrix
open Front Flow Exec
open Dispatch (Location)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {w e r z : H.E} {x row col n d i m y : Nat}
  {op : Op H.E .unit} {fp : List Location} {v : Val} {P : ProductEvents H}

theorem cell_get (x col : Nat) (hr : row<128) (hd : d<n) :
    (cells x col n)[n*row+d]? = some (some 1,.cell x row (col+d)) := by
  rw [cells,List.getElem?_map,rectangle,List.flatMap_def,
    flatten_getElem? (n:=n) (by
      intro z h
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
      simp) hd]
  simp [List.getElem?_range,hr,hd]

theorem cell_space (H : History c S p f a) (x row col : Nat) :
    H.X.space (some 1,.cell x row col) = .tmem := by
  simp only [H.graph.space,Launches.prog,Option.bind_some,H.launches]
  rfl

theorem unit_get (unit : H.X.ev e=.unit z ⟨cells x col n,op⟩)
    (hr : row<128) (hd : d<n) :
    (H.X.fp e)[n*row+d]? = some (some 1,.cell x row (col+d)) := by
  rw [fp_unit unit,List.getElem?_map,cell_get x col hr hd]
  rfl

private theorem UnitCell.of_unit (unit : H.X.ev e=.unit z ⟨fp,op⟩)
    (input : ∀ a, op.operand? ≠ some (.map a))
    (hit : H.X.In e (some 1,.cell x row col))
    (addr : S.host.address fp=some 0) : UnitCell H x row col e := by
  refine ⟨⟨z,_,unit⟩,hit,proxy_tmem hit (cell_space H _ _ _) ?_ ?_,?_⟩
  · intro a
    rw [Exec.operand?,acc?,unit]
    exact input a
  · simp only [Exec.proxy,unit]
    split_ifs <;> simp
  rw [Exec.address,unit]; exact addr

theorem UnitCell.write
    (unit : H.X.ev e=.unit z ⟨[(some 1,.cell x row col)],.write .weak y⟩) :
    UnitCell H x row col e := by
  exact .of_unit unit (by simp [Op.operand?]) (by rw [In,fp_unit unit]; exact .head _) rfl

theorem UnitCell.read
    (unit : H.X.ev e=.unit z ⟨[(some 1,.cell x row col)],.read .weak (.feed .tmem) v⟩) :
    UnitCell H x row col e := by
  exact .of_unit unit (by simp [Op.operand?]) (by rw [In,fp_unit unit]; exact .head _) rfl

theorem UnitCell.store (unit : H.X.ev e=.unit z ⟨cells x col n,.write .weak y⟩)
    (hr : row<128) (hd : d<n) : UnitCell H x row (col+d) e :=
  .of_unit unit (by simp [Op.operand?]) (List.mem_of_getElem? (unit_get unit hr hd))
    (cell_addr S x col (Nat.zero_lt_of_lt hd))

theorem UnitCell.load {tag : AsyncOperand}
    (unit : H.X.ev e=.unit z ⟨cells x col n,.read .weak (.feed tag) v⟩)
    (hr : row<128) (hd : d<n) (kind : tag=.acc ∨ tag=.tmem) :
    UnitCell H x row (col+d) e :=
  .of_unit unit (by rcases kind with rfl|rfl <;> simp [Op.operand?])
    (List.mem_of_getElem? (unit_get unit hr hd)) (cell_addr S x col (Nat.zero_lt_of_lt hd))

theorem ProductAt.written (p : ProductAt H x col n P) (hr : row<128) (hd : d<n) :
    UnitCell H x row (col+d) P.write := .store p.stored hr hd

theorem Accumulated.read (p : Accumulated H x col n P) (hr : row<128) (hd : d<n) :
    UnitCell H x row (col+d) P.acc := .load p hr hd (.inl rfl)

theorem into_rectangle {tag}
    (read : H.X.ev r=.unit z ⟨cells x col n,.read .weak (.feed tag) (.num m)⟩)
    (write : H.X.ev w=.unit e ⟨[(some 1,.cell x row (col+d))],.write .weak y⟩)
    (hr : row<128) (hd : d<n) (hy : y<2^32)
    (source : H.X.rf w (some 1,.cell x row (col+d)) r) :
    Lachesis.bits m (32*(n*row+d)) 32 = y := by
  have out := read_bits source (m:=m) (n:=y) (j:=0) (by rw [rv,acc?,read];rfl)
    (by rw [wv,acc?,write]) (unit_get read hr hd)
    (by rw [fp_unit write];rfl) (by rw [cell_space];rfl)
  simpa only [Lachesis.bits,Nat.mul_zero,pow_zero,Nat.div_one,Nat.mod_eq_of_lt hy] using out

theorem from_rectangle
    (read : H.X.ev r=.unit z ⟨[(some 1,.cell x row (col+d))],.read .weak (.feed .tmem) (.num m)⟩)
    (write : H.X.ev w=.unit e ⟨cells x col n,.write .weak y⟩)
    (hr : row<128) (hd : d<n)
    (source : H.X.rf w (some 1,.cell x row (col+d)) r) :
    m = Lachesis.bits y (32*(n*row+d)) 32 := by
  have rd := (H.ok.wf.rf_wf _ _ _ source).2.1
  have value : H.X.rv r=.num m := by rw [rv,acc?,read];rfl
  have small : m<2^32 := by
    rcases H.ok.wf.rv_wf r rd with ⟨obj,_⟩|⟨⟨_,eq,lt⟩,_⟩
    · simp [value,Val.obj] at obj
    cases value.symm.trans eq
    rw [fp_unit read,List.map_singleton,List.map_singleton,List.sum_singleton] at lt
    change m < 2^(H.X.space (some 1,.cell x row (col+d))).bits at lt
    rw [cell_space] at lt
    exact lt
  have out := read_bits source (n:=y) (i:=0) value (by rw [wv,acc?,write])
    (by rw [fp_unit read];rfl) (unit_get write hr hd) (by rw [cell_space];rfl)
  simpa only [Lachesis.bits,Nat.mul_zero,pow_zero,Nat.div_one,Nat.mod_eq_of_lt small] using out

end Lachesis.FA4SplitContext.Tile.Matrix
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.into_rectangle
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.from_rectangle
