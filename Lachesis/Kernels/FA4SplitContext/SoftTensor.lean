import Kernels.FA4SplitContext.SoftWords
import Kernels.FA4SplitContext.CorrTensorCells
import Kernels.FA4SplitContext.Units

/-! # The first stage of a Tensor Memory instruction

An instruction may stop after issuing the unit and before collecting
its offers. The unit is present even then. Indexing it requires only
the issue event and the instruction shape, never the offers. -/

namespace Lachesis.FA4SplitContext.Prepare
open Front Flow
open Dispatch (Record Location)
variable {c : Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread}
  {e : Env Reg Location} {pc m addr i j : Nat} {r : Record}
  {ls : List Location} {w : Nat → Nat} {vs : List Nat}
  {q : H.E} {l : Location}

theorem tensor_issued {kind ops check}
    (shape : (tensor e pc addr kind ops check).shape m r) :
    ∃ post u, r = ⟨[.issue kind]::post,[ops u]⟩ := by
  rcases shape with ⟨s,u,_,_,rfl|⟨rfl,_⟩⟩ <;> exact ⟨_,u,rfl⟩

theorem read_cell_shape (shape : (tcRead e pc addr ls w).shape m r) :
    ∃ post, ∃ us : List (Access Location Nat .unit), r = ⟨[.issue .tcLd]::post,[us]⟩ ∧ us.length = ls.length ∧
      ∀ (j : Nat) l, ls[j]? = some l → ∃ v,
        us[j]? = some ⟨[l],.read .weak (.feed .tmem) v⟩ := by
  unfold tcRead at shape
  obtain ⟨post,u,rfl⟩ := tensor_issued shape
  refine ⟨post,_,rfl,by simp,?_⟩
  intro j l h
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp h
  refine ⟨u.unit 0 j,?_⟩
  rw [List.getElem?_eq_getElem (by simpa using lt)]
  simp [eq]

theorem write_cell_shape (shape : (tcWrite e pc addr ls vs).shape m r)
    (len : vs.length = ls.length) :
    ∃ post, ∃ us : List (Access Location Nat .unit), r = ⟨[.issue .tcSt]::post,[us]⟩ ∧ us.length = ls.length ∧
      ∀ (j : Nat) l, ls[j]? = some l → ∃ v, v < 2^32 ∧
        us[j]? = some ⟨[l],.write .weak v⟩ := by
  unfold tcWrite at shape
  obtain ⟨post,u,rfl⟩ := tensor_issued shape
  refine ⟨post,_,rfl,by simp [len],?_⟩
  intro j l h
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp h
  refine ⟨vs[j]'(by omega)%2^32,Nat.mod_lt _ (by decide),?_⟩
  rw [List.getElem?_eq_getElem (by simp [len,lt])]
  simp [eq]

theorem read_cell_event (U : H.Units) (hr : (H.runs t)[i]? = some r)
    (shape : (tcRead e pc addr ls w).shape m r)
    (own : H.X.ev q = .own t (t,i) 0 (.issue .tcLd))
    (loc : ls[j]? = some l) :
    ∃ y v, H.X.ev y = .unit q ⟨[l],.read .weak (.feed .tmem) v⟩ ∧
      ∀ x, v = .num x → x < 2^32 → readCell r j = x := by
  obtain ⟨post,us,rfl,_,cells⟩ := read_cell_shape shape
  obtain ⟨v,hv⟩ := cells _ _ loc
  obtain ⟨ix,step,_⟩ := U hr own
  refine ⟨ix j,v,step j _ hv,?_⟩
  rintro x rfl lt
  exact readCell_eq (by simp [hv]) lt

theorem write_cell_event (U : H.Units) (hr : (H.runs t)[i]? = some r)
    (shape : (tcWrite e pc addr ls vs).shape m r) (len : vs.length = ls.length)
    (own : H.X.ev q = .own t (t,i) 0 (.issue .tcSt))
    (loc : ls[j]? = some l) :
    ∃ y, H.X.ev y = .unit q ⟨[l],.write .weak (writeCell r j)⟩ ∧ writeCell r j < 2^32 := by
  obtain ⟨post,us,rfl,_,cells⟩ := write_cell_shape shape len
  obtain ⟨v,lt,hv⟩ := cells _ _ loc
  obtain ⟨ix,step,_⟩ := U hr own
  have word : writeCell ⟨[.issue .tcSt]::post,[us]⟩ j = v := writeCell_eq (by simp [hv])
  rw [word]
  exact ⟨ix j,step j _ hv,lt⟩

end Lachesis.FA4SplitContext.Prepare
