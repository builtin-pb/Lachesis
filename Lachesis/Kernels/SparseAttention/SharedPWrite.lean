import Kernels.SparseAttention.SharedPTypes
import Kernels.SparseAttention.SharedPFence
import Kernels.SparseAttention.OutputFence

/-! # Visibility of P: same lane across writes, release to the value issuer -/

namespace Lachesis.SparseAttention.Memory.Publication
open Front Progress Exec

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t s : Thread k}
    {i n j a w p I c z u w' q J l b : Nat} {x y : H.E}

theorem Write.alone (clock : Bank.Clock H) (left : Write H t i w p I j a c z x)
    (right : Write H s n w' q J l b c z y) (eq : I+j = J+l) : x = y := by
  obtain ⟨rfl,rfl⟩ := owner left.lane right.lane left.part right.part left.word.cta
    right.word.cta left.word.min left.word.max right.word.min right.word.max
  have va := left.tile
  have vb := right.tile
  obtain ⟨rfl,rfl,rfl⟩ : p = q ∧ w = w' ∧ I = J := by
    rcases left.visit.compare right.visit with h|h|h
    · exact h
    · omega
    · omega
  obtain rfl := Nat.add_left_cancel eq
  obtain ⟨_,_,_,mark,cell,_⟩ := left.stamp
  obtain ⟨_,h1,_,yes⟩ := left.word.record
  obtain ⟨_,h2,_,also⟩ := right.word.record
  obtain rfl := (left.prior.store mark cell h1 yes).same (unique clock cell)
    (right.prior.store mark cell h2 also)
  obtain ⟨_,_,ey⟩ := right.word.event
  exact left.word.single _ _ right.hit ey

theorem Write.earlier (clock : Bank.Clock H) (left : Write H t i w p I j a c z x)
    (right : Write H s n w' q J l b c z y) (lt : I+j < J+l) : H.X.Cause x y := by
  obtain ⟨rfl,rfl⟩ := owner left.lane right.lane left.part right.part left.word.cta
    right.word.cta left.word.min left.word.max right.word.min right.word.max
  have il := left.stamp.before clock right.stamp left.prior right.prior
    (by unfold whenWritten time; split_ifs <;> omega)
  obtain ⟨_,_,ew⟩ := left.word.event
  obtain ⟨_,_,ey⟩ := right.word.event
  exact H.ok.po_acc_cause (H.po ew ey (.inl il)) ew ey
    (by rw [proxy,ew]) (by rw [proxy,ey])

theorem Write.publish (O : Order H) (left : Write H t i w p I j a c z x)
    (right : Load H s n w' q J l b u c z y) (le : I+j ≤ J+l) : H.X.Cause x y := by
  have same : t.1 = s.1 := Fin.ext (left.word.cta.trans right.cta.symm)
  have cell : Bank.Cell 229552 := by unfold Bank.Cell; decide
  obtain ⟨_,_,_,head,read,local_⟩ := right.source.event
  obtain ⟨_,_,_,tick,ew,base⟩ := right.stamp.acquire O.clock right.enter rfl head rfl
    cell (on_route right.visit) (.pReady right.issuer right.tile) le_rfl
  have hz : (⟨w',q,J⟩ : Job) ∈ work k H.runs t.1 := by rw [same]; exact on_route right.visit
  obtain ⟨g,_,_,tag,ea,sync⟩ := O.release same (by decide) hz (.pFull left.lane right.tile) tick ew
  obtain ⟨r,hr,four,_⟩ := left.word.record
  have ig : i < g := by
    refine lt_of_le_of_ne (left.stamp.until O.clock left.prior tag cell hz
      (.pFull left.lane right.tile) (by dsimp [whenWritten,time]; split <;> omega)) ?_
    rintro rfl
    obtain ⟨_,h,kind,_⟩ := O.clock.tag tag
    cases hr.symm.trans h
    generalize t.2.val = seat at kind
    cases kind with
    | arrive => simp [Four,Shield.arriveRec] at four
    | _ => omega
  obtain ⟨b,f,ib,bg,ef⟩ := from_store left.lane hr four tag ea ig
  obtain ⟨_,_,ex⟩ := left.word.event
  have arrive := (CausalPo.ordinary (H.po ef ea (.inl bg))
    (by rw [tcgen05,ef]) (by rw [tcgen05,ea];rfl)).base
  have path := sync.base (not_restrictedFence_acc ea) (not_restrictedFence_acc ew)
  exact History.source_cause same ex ef head read local_ ib ((arrive.trans path).trans base)

end Lachesis.SparseAttention.Memory.Publication
#print axioms Lachesis.SparseAttention.Memory.Publication.Write.publish
