import Kernels.SparseAttention.MemoryAfter
import Kernels.SparseAttention.MemoryRelease
import Kernels.SparseAttention.MemoryStamp
import Kernels.SparseAttention.MemoryBody

/-! # A reported Tensor Memory unit reaches another through a commit -/

namespace Lachesis.SparseAttention.Memory
open Front Progress Exec

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t s : Thread k}
    {i j q m n p I h z c w w' p' J o a b r : Nat} {e f u v : H.E} {op op' : AsyncOp}
    {x y : Option AsyncOperand} {l l' : Bool} {S T : Cursor} {A B : Job}

theorem Cell.noMap (site : Cell t w p I h z S op x l) : ∀ n, x ≠ some (.map n) := by
  cases site with
  | score _ _ _ _ d | product _ _ _ _ _ d =>
    rcases d with ⟨rfl,_⟩|⟨rfl,_⟩ <;> intro <;> nofun
  | _ => intro; nofun

theorem Cell.tc (site : Cell t w p I h z S op x l) : op.tcgen05 = true := by
  cases site <;> rfl

namespace Tensor

theorem diff (left : Tensor H e s i w p I h z S op x l)
    (head : H.X.ev v = .own s (s,j) 0 (.issue op')) (ne : op ≠ op') : i ≠ j := by
  rintro rfl
  obtain ⟨_,hr,one⟩ := left.one
  obtain ⟨_,he,_⟩ := left.body.head
  cases CLC.one_own he head hr ⟨_,one⟩
  cases he.symm.trans head
  exact ne rfl

theorem plain (clock : Bank.Clock H) (left : Tensor H e s i w p I h z S op x l)
    (hit : H.X.In e (.cell c h z)) : H.X.obj e = false := by
  obtain ⟨_,_,hi⟩ := left.body.head
  exact not_object clock hit (by rw [hi]; nofun)

theorem from_report (clock : Bank.Clock H)
    (left : Tensor H e s i w p I h z S op x l)
    (right : Tensor H f t j w' p' J h z T op' y l')
    (hit : H.X.In e (.cell c h z)) (hit' : H.X.In f (.cell c h z))
    (ne : s ≠ t ∨ i ≠ j) (report : H.X.ReportedTo e v) (issued : H.X.issueOf f = some v) :
    H.X.Cause e f :=
  left.body.cause right.body ne hit hit' left.site.noMap right.site.noMap
    (report.base (right.plain clock hit') issued)

theorem bridge (O : Order H) (same : s.1 = t.1)
    (left : Tensor H e s i w p I h z S op x l)
    (right : Tensor H f t j w' p' J h z T op' y l')
    (hit : H.X.In e (.cell c h z)) (hit' : H.X.In f (.cell c h z))
    (done : op.committed = true)
    (first : Stamp H s S a) (last : Stamp H t T b)
    (box : 229416 ≤ o ∧ o < 229488)
    (ha : A ∈ work k H.runs s.1) (give : Pulse s A (Progress.give m o r 0))
    (hb : B ∈ work k H.runs t.1) (wait : Pulse t B (Progress.wait n o (r+1)))
    (before : a < m) (edge : m < n) (after : n ≤ b) : H.X.Cause e f := by
  have cell : Bank.Cell o := by unfold Bank.Cell; omega
  obtain ⟨u,hu,ei⟩ := left.body.head
  obtain ⟨v,hv,fi⟩ := right.body.head
  obtain ⟨q,w,y,tick,ew,base⟩ := last.acquire O.clock right.enter right.site.mark.1 hv
    right.site.tc cell hb wait after
  obtain ⟨g,k,signal,_,tag,ea,es,sync⟩ := O.commit same box ha give tick ew
  have ig : i < g := lt_of_le_of_ne (first.until O.clock left.prior tag cell ha give before)
    (left.diff ea (by rintro rfl; cases done))
  have reported := Exec.Issued.reported (x := e) (i := u) (a := op) (s := signal)
    ⟨ei,by rw [asyncOp,hu]⟩ (left.plain O.clock hit) done (H.po hu ea (.inl ig))
    (by rw [asyncOp,ea]) (by rw [issueOf,es])
  have path := sync.base (by rintro ⟨_,_,_,_,h⟩; rw [es] at h; cases h)
    (not_restrictedFence_acc ew)
  apply left.from_report O.clock right hit hit' _ ⟨signal,reported,path.trans base⟩ fi
  apply or_iff_not_imp_left.mpr
  intro eq
  obtain rfl := not_not.mp eq
  exact (first.before O.clock last left.prior right.prior
    (lt_of_lt_of_le (before.trans edge) after)).ne

end Tensor
end Lachesis.SparseAttention.Memory
#print axioms Lachesis.SparseAttention.Memory.Tensor.bridge
