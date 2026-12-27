import Kernels.SparseAttention.GrantProgram
import Kernels.SparseAttention.GrantScan
import Kernels.SparseAttention.GuideProgram
import Kernels.SparseAttention.AtTick
import Kernels.SparseAttention.HangItinerary

/-! # Every pending barrier has witnessed the corresponding completions -/

namespace Lachesis.SparseAttention.Grant
open Front

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {i j m n l : Nat} {r : Rec} {s : Stage} {b : Bool} {q : Tree}
    {ts : List (Option Tree.Item)} {e : H.E}

theorem scan (hw : wp t < 4) (past : H.Past t i) (len : i ≤ (H.runs t).length)
    (path : (Tree.plan (env k d t)).Path 0 (Tree.program t (tasks k H.runs t.1))
      ((H.runs t).take i) ts m q) :
    ∃ n s, Scan H t (rounds k (Progress.work k H.runs t.1)) i n s ∧ Checks t.1 n s q := by
  let l := rounds k (Progress.work k H.runs t.1)
  have start : Scan H t l 0 l .clean := ⟨by simp [Named.turn],fun {_ _ _} lt => by omega⟩
  have hit : ∀ a r, ((H.runs t).take i)[a]? = some r →
      (H.runs t)[0+a]? = some r ∧ H.Here t (0+a) := by
    intro a r hr
    rw [Nat.zero_add]
    rw [List.getElem?_take] at hr
    split at hr
    · exact ⟨hr,past a (by assumption)⟩
    · contradiction
  have last := start.patch (Checks.program hw) path hit
  rw [List.length_take,min_eq_left len,Nat.zero_add] at last
  exact last

theorem placed (hw : wp t < 4) (past : H.Past t i)
    (hr : (H.runs t)[i]? = some r) (ne : r ≠ ⟨[],[]⟩) :
    ∃ n s z m, Scan H t (rounds k (Progress.work k H.runs t.1)) i n s ∧
      Rule t.1 n s r m z := by
  obtain ⟨_,script⟩ := H.scripts t
  obtain ⟨_,_,_,_,_,path,node⟩ := script.locate past hr ne
  obtain ⟨n,s,at_,check⟩ := scan hw past (List.getElem?_eq_some_iff.mp hr).1.le path
  cases check with
  | step _ h _ => exact ⟨n,s,_,_,at_,h _ _ _ _ node.2.2.2⟩

theorem issue (he : H.X.ev e = .own t (t,i) 0 (.issue (if b then .tcSt else .tcLd))) :
    ∃ r, (H.runs t)[i]? = some r ∧ Issued r b := by
  obtain ⟨_,j,eq,ev⟩ := H.own he
  cases eq
  obtain ⟨r,hr,h⟩ := Option.bind_eq_some_iff.mp ev
  exact ⟨r,hr,j,h⟩

theorem Scan.finished (at_ : Scan H t l j n .clean)
    (he : H.X.ev e = .own t (t,i) 0 (.issue (if b then .tcSt else .tcLd)))
    (lt : i < j) : Done H t i j b := by
  obtain ⟨_,hr,h⟩ := issue he
  rcases at_.seen lt hr h with eq|⟨_,_,_,_,_,ne⟩|done
  · cases eq
  · exact (ne rfl).elim
  · exact done

theorem returned (hw : wp t < 4) (past : H.Past t i)
    (hr : (H.runs t)[i]? = some r) (free : Free r) :
    Named.turn (H.runs t) t.1 .all i = rounds k (Progress.work k H.runs t.1) := by
  obtain ⟨_,_,_,_,at_,rule⟩ := placed hw past hr (by rintro rfl; exact (Plain.empty (c := t.1)).noFree free)
  have h := at_.count
  rw [rule.close free,Nat.add_zero] at h
  exact h

theorem closed {x y : Val} (hw : wp t < 4) (past : H.Past t j)
    (hr : (H.runs t)[j]? = some r) (mark : Named.Mark t.1 .all r x y)
    (last : Named.turn (H.runs t) t.1 .all j+1 = rounds k (Progress.work k H.runs t.1))
    (he : H.X.ev e = .own t (t,i) 0 (.issue (if b then .tcSt else .tcLd))) :
    Done H t i j b := by
  obtain ⟨_,_,_,_,at_,rule⟩ := placed hw past hr (by rintro rfl; cases mark.1)
  have eq := (rule.last x y mark).2 (by have := at_.count; omega)
  rw [eq] at at_
  apply at_.finished he
  obtain ⟨rec_,hi,is⟩ := issue he
  rcases lt_trichotomy i j with l|e|g
  · exact l
  · subst i
    obtain rfl := Option.some.inj (hi.symm.trans hr)
    obtain ⟨p,hit⟩ := is
    have hx := Named.classify past hr
    rcases hx with bare|⟨_,_,_,_,_,rfl⟩
    · obtain ⟨u,hu⟩ := mark
      exact (bare.own _ (List.mem_of_getElem? u) _ (.head _) _ _ (.head _)).elim
    · rcases p with _|_|p <;> cases hit
  · obtain ⟨_,_,_,_,seen,atI⟩ := placed hw (H.past_of he) hi
      (by rintro rfl; exact (Plain.empty (c := t.1)).idle _ is)
    have pos := (atI.issue b is).1
    have := seen.count
    have upper := Named.turn_mono (rs := H.runs t) (c := t.1) (b := .all) (show j+1 ≤ i from g)
    rw [Named.turn_succ hr mark] at upper
    omega

end Lachesis.SparseAttention.Grant

namespace Lachesis.SparseAttention.History
open Front

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {i j : Nat} {b : MbOp} {st : Bool} {e : H.E}

theorem finished (hw : wp t < 4)
    (hi : H.X.ev e = .own t (t,i) 0 (.issue (if st then .tcSt else .tcLd)))
    (hj : H.AtTick t j b) (past : H.Past t j) (lt : i < j) :
    ∃ m n x y, i < m ∧ m < n ∧ n < j ∧ H.X.ev x = .own t (t,m) 2 (.asyncWait (.tc st)) ∧
      H.X.ev y = .own t (t,n) 0 (.fence .tcBefore) := by
  obtain ⟨_,_,_,_,_,path,hr,_,tick⟩ := hj
  obtain ⟨_,_,at_,check⟩ := Grant.scan hw past (List.getElem?_eq_some_iff.mp hr).1.le path
  cases check with
  | step quiet _ _ =>
    rw [quiet (by rw [tick]; nofun)] at at_
    exact at_.finished hi lt

end Lachesis.SparseAttention.History
#print axioms Lachesis.SparseAttention.History.finished
#print axioms Lachesis.SparseAttention.Grant.closed
