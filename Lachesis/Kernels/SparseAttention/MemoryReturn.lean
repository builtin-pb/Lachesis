import Kernels.SparseAttention.MemoryBridge
import Kernels.SparseAttention.GrantFinished

/-! # A previous lane transfer finishes before a matrix issue

The return can be in a later tile than the load. This includes
disposal of a previous row's accumulator by its final output load. -/

namespace Lachesis.SparseAttention.Memory.Tensor
open Front Progress Exec

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t s : Thread k}
    {i j m n p I h z c w w' p' J o a b r seat : Nat} {e f : H.E} {op' : AsyncOp}
    {x y : Option AsyncOperand} {l l' st : Bool} {S T : Cursor} {A B : Job}

theorem returned (O : Order H) (same : s.1 = t.1) (hw : wp s < 4) (mm : wp t = 8)
    (left : Tensor H e s i w p I h z S (if st then .tcSt else .tcLd) x l)
    (right : Tensor H f t j w' p' J h z T op' y l')
    (hit : H.X.In e (.cell c h z)) (hit' : H.X.In f (.cell c h z))
    (first : Stamp H s S a) (last : Stamp H t T b)
    (box : 229544 ≤ o ∧ o < 229624)
    (ha : A ∈ work k H.runs s.1) (give : Pulse s A (Progress.give m o r seat))
    (hb : B ∈ work k H.runs t.1) (wait : Pulse t B (Progress.wait n o (r+1)))
    (before : a < m) (after : n ≤ b) : H.X.Cause e f := by
  have cell : Bank.Cell o := by unfold Bank.Cell; omega
  obtain ⟨u,hu,ei⟩ := left.body.head
  obtain ⟨v,hv,fi⟩ := right.body.head
  obtain ⟨q,w,y,tick,ew,base⟩ := last.acquire O.clock right.enter right.site.mark.1 hv
    right.site.tc cell hb wait after
  obtain ⟨g,sender,_,tag,ea,sync⟩ := O.release same box ha give tick ew
  have ig : i < g := by
    refine lt_of_le_of_ne (first.until O.clock left.prior tag cell ha give before) ?_
    rintro rfl
    obtain ⟨_,hr,one⟩ := left.one
    cases CLC.one_own hu ea hr ⟨_,one⟩
    cases hu.symm.trans ea
  obtain ⟨a,b,se,ef,ia,ab,bg,hs,hf⟩ := History.finished hw hu tag (H.past_of ea) ig
  have issued : H.X.Issued e u (if st then .tcSt else .tcLd) := ⟨ei,by rw [asyncOp,hu]⟩
  have reported := issued.wait_before (left.plain O.clock hit) hs hf
    (H.po hu hs (.inl ia)) (H.po hs hf (.inl ab))
  have fence := path_plain (H.po hf ea (.inl bg)) (.inr ⟨_,_,_,hf⟩) (by rw [tcgen05,ea];rfl)
  have cross := sync.base (not_restrictedFence_acc ea) (not_restrictedFence_acc ew)
  exact left.from_report O.clock right hit hit' (.inl (by rintro rfl; omega))
    (reported.trans ((fence.trans cross).trans base)) fi

end Lachesis.SparseAttention.Memory.Tensor
#print axioms Lachesis.SparseAttention.Memory.Tensor.returned
