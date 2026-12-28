import Kernels.FA4SplitContext.CorrProductCell

/-! # Order at a component
The two pipelines give local order. The receipt of a correction credit
and the observation of a score commit give the cross-warp edges. -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Block
open Front Flow Prepare Tile Matrix Exec
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {B : Block c} {t : S.Thread} {g : Groups H}
  {i j d u : Nat} {w r z : H.E} {L : Lane H B t} {s v : Bool}

theorem AtCell.ordered (A : AtCell L u d g i s w) (Z : AtCell L u d g j v r)
    (C : Chain L u g) (hd : d<128) (lt : i<j) (conflict : s=true ∨ v=true) :
    H.X.BaseCause w r := by
  have writes : H.X.Writes w ∨ H.X.Writes r := by
    rcases conflict with rfl|rfl
    · exact .inl (A.writes C)
    exact .inr (Z.writes C)
  cases A with
  | product hm ha =>
    have a := C.records.value _ hm _ ha
    cases Z with
    | product hn hb =>
      have b := C.records.value _ hn _ hb
      exact (a.write_write b (C.records.valueOrder _ hm _ ha _ hn _ hb (by omega))).reach
    | input hn hb add =>
      have b := C.records.value _ hn _ hb
      exact (a.write_read b (C.records.runningValue _ hn _ hb add)
        (C.records.valueOrder _ hm _ ha _ hn _ hb (by omega))).reach
    | lane T =>
      exact (C.order hd T _ hm _ ha _ a.issue_write).1 (by omega)
  | input hm ha add =>
    have a := C.records.value _ hm _ ha
    have acc := C.records.runningValue _ hm _ ha add
    cases Z with
    | product hn hb =>
      have b := C.records.value _ hn _ hb
      exact (a.read_write b acc (C.records.valueOrder _ hm _ ha _ hn _ hb (by omega))).reach
    | input _ _ _ => simp at conflict
    | lane T =>
      exact (C.order hd T _ hm _ ha _ acc.issue_read).1 (by omega)
  | lane T =>
    cases Z with
    | product hn hb =>
      exact (C.order hd T _ hn _ hb _ (C.records.value _ hn _ hb).issue_write).2 (by omega)
    | input hn hb add =>
      exact (C.order hd T _ hn _ hb _ (C.records.runningValue _ hn _ hb add).issue_read).2
        (by omega)
    | lane U =>
      exact (T.serial U C.half hd (.inl (by omega)) writes).reach

theorem AtCell.cause (A : AtCell L u d g i s w) (Z : AtCell L u d g j v r)
    (C : Chain L u g) (hd : d<128) (lt : i<j) (conflict : s=true ∨ v=true)
    (ne : w≠r) : H.X.Cause w r :=
  (A.unit C hd).cause (Z.unit C hd) (A.ordered Z C hd lt conflict) ne

theorem AtCell.paired (A : AtCell L u d g i false r) (Z : AtCell L u d g j true w)
    (C : Chain L u g) (hd : d<128) (eq : i=j) :
    H.X.Cause r w ∨ H.X.SameUnit w r := by
  have load := A.unit C hd
  have saved := Z.unit C hd
  have writes := Z.writes C
  have ne : r≠w := by rintro rfl;exact (A.reads C).2 writes
  cases A with
  | @input m a hm ha add =>
    cases Z with
    | @product n b hn hb =>
      rw [show n=m by omega,show b=a by omega]
      exact .inr ((C.records.value _ hm _ ha).same (C.records.runningValue _ hm _ ha add))
    | lane T => omega
  | lane T =>
    cases Z with
    | product _ _ => omega
    | lane U =>
      exact .inl (load.cause saved (T.serial U C.half hd
        (.inr ⟨by omega,rfl,rfl⟩) (.inr writes)).reach ne)

end Lachesis.FA4SplitContext.Corr.Fix.Block
#print axioms Lachesis.FA4SplitContext.Corr.Fix.Block.AtCell.ordered
#print axioms Lachesis.FA4SplitContext.Corr.Fix.Block.AtCell.paired
