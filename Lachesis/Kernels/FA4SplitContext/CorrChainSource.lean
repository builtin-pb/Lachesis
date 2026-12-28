import Kernels.FA4SplitContext.MatrixLifetime
import Kernels.FA4SplitContext.MatrixGroups

/-! # The most recent write of a Tensor Memory cell
An accumulating MMA reads and writes the same cell. Its own write cannot
answer this read. The model's dependency edge excludes that choice even
though separate operands of one instruction need no causal edge. -/
namespace Lachesis.FA4SplitContext.Tile.Matrix
open Front Flow Exec
open Dispatch (Location)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {w e r : H.E} {x row col i j m n : Nat} {l : Location}

structure UnitCell (H : History c S p f a) (x row col : Nat) (e : H.E) : Prop where
  unit : ∃ z b, H.X.ev e = .unit z b
  hit : H.X.In e (some 1,.cell x row col)
  proxy : H.X.proxy e = .generic
  address : H.X.address e = some 0

theorem UnitCell.cause (a : UnitCell H x row col w) (b : UnitCell H x row col r)
    (path : H.X.BaseCause w r) (ne : w ≠ r) : H.X.Cause w r :=
  path.cause ne a.proxy b.proxy (a.address.trans b.address.symm)

theorem cell_addr (S : Launches) (x col : Nat) (pos : 0<n) :
    S.host.address (cells x col n) = some 0 := by
  unfold cells
  have ne : rectangle x col 128 n ≠ [] := rectangle_nonempty (by decide) pos
  generalize eq : rectangle x col 128 n = ls at ne ⊢
  cases ls with
  | nil => contradiction
  | cons l ls =>
    obtain ⟨_,_,_,_,rfl⟩ := mem_rectangle.mp
      (show l ∈ rectangle x col 128 n by rw [eq]; exact .head _)
    rfl

private theorem boundary {v} {t : S.Thread} {q k} {op : Upd} (pos : 0<n)
    (ev : H.X.ev e=.own t q k (.acc ⟨cells x 0 n,.rmw .weak op none v⟩)) :
    H.X.proxy e=.generic ∧ H.X.address e=some 0 := by
  constructor
  · rw [proxy,ev]
  rw [address,ev]
  exact cell_addr S x 0 pos

theorem UnitCell.only_unit (a : UnitCell H x row col w) (b : UnitCell H x row col r)
    (L : Tensor.Lifetime H) (wr : H.X.Writes w)
    (pure : ¬H.X.Writes r)
    (first : H.X.Cause w r)
    (source : H.X.rf e (some 1,.cell x row col) r) :
    ¬H.X.IsInit e ∧ ¬H.X.IsThread e ∧ (e≠w → ¬H.X.Cause e w) := by
  obtain ⟨write,_,mem,_⟩ := H.ok.wf.rf_wf _ _ _ source
  obtain ⟨_,_,wUnit⟩ := a.unit
  obtain ⟨_,_,rUnit⟩ := b.unit
  have nw : ¬H.X.IsInit w := by rintro ⟨_,_,bad⟩; cases wUnit.symm.trans bad
  have different : w ≠ r := by rintro rfl; exact pure wr
  have earlier : e≠w → ¬H.X.Cause e w := fun ne old =>
    H.ok.no_read_overwritten source wr a.hit ne.symm different first
      (H.ok.co_of_cause write wr ⟨_,mem,a.hit⟩ ne old)
  refine ⟨fun init => H.ok.no_read_init source init wr a.hit nw different first,?_,earlier⟩
  rintro ⟨_,_,_,_,ev⟩
  have ne : e≠w := by rintro rfl; cases ev.symm.trans wUnit
  rcases L ev mem with ⟨⟨_,_,rfl⟩,grant⟩|⟨⟨_,rfl⟩,free⟩
  · obtain ⟨pr,addr⟩ := boundary (n:=512) (by decide) ev
    exact earlier ne ((grant wUnit a.hit).cause ne pr a.proxy (addr.trans a.address.symm))
  obtain ⟨pr,addr⟩ := boundary (n:=512) (by decide) ev
  have neq : r ≠ e := by rintro rfl; exact pure write
  exact H.ok.not_cause_rf source ((free rUnit b.hit).cause neq b.proxy pr (b.address.trans addr.symm))

theorem UnitCell.read_from (a : UnitCell H x row col w) (b : UnitCell H x row col r)
    (L : Tensor.Lifetime H) (wr : H.X.Writes w)
    (rd : H.X.Reads r) (pure : ¬H.X.Writes r)
    (first : H.X.Cause w r)
    (last : ∀ z, H.X.Writes z → H.X.In z (some 1,.cell x row col) →
      ¬H.X.IsInit z → ¬H.X.IsThread z → z≠w →
      H.X.Cause z w ∨ H.X.Cause r z ∨ H.X.SameUnit z r) :
    H.X.rf w (some 1,.cell x row col) r := by
  obtain ⟨z,source⟩ := H.ok.wf.rf_total _ _ rd b.hit
  obtain ⟨write,_,mem,_⟩ := H.ok.wf.rf_wf _ _ _ source
  by_cases eq : z=w
  · rwa [eq] at source
  obtain ⟨live,body,earlier⟩ := a.only_unit b L wr pure first source
  have same := ((last z write mem live body eq).resolve_left (earlier eq)).resolve_left
    (H.ok.not_cause_rf source)
  obtain ⟨d,hz,hr⟩ := same
  have dep : H.X.Before r z := .single (.inr (.inl ⟨⟨d,hr,hz⟩,pure,write⟩))
  exact ((H.ok.time.2 _ _ _ source) dep).elim

theorem read_bits (source : H.X.rf w l r)
    (value : H.X.rv r = .num m) (output : H.X.wv w = .num n)
    (reader : (H.X.fp r)[i]? = some l) (writer : (H.X.fp w)[j]? = some l)
    (width : (H.X.space l).bits = 32) :
    Lachesis.bits m (32*i) 32 = Lachesis.bits n (32*j) 32 := by
  have rd := (H.ok.wf.rf_wf _ _ _ source).2.1
  rcases H.ok.wf.rv_wf r rd with ⟨obj,_⟩|⟨_,parts⟩
  · simp [value,Val.obj] at obj
  have part := (parts _ _ source).2 i j (Lachesis.bits n (32*j) 32) reader writer
    (by rw [output,width]; rfl)
  rw [width,value] at part
  exact Option.some.inj part

theorem read_number (rd : H.X.Reads r)
    (good : ∀ w l, H.X.rf w l r → ∃ n, H.X.wv w = .num n) :
    ∃ m, H.X.rv r = .num m := by
  rcases H.ok.wf.rv_wf r rd with ⟨obj,w,l,src,eq⟩|⟨⟨m,eq,_⟩,_⟩
  · obtain ⟨_,v⟩ := good w l src
    rw [eq,v] at obj
    cases obj
  exact ⟨m,eq⟩

end Lachesis.FA4SplitContext.Tile.Matrix
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.UnitCell.read_from
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.read_bits
