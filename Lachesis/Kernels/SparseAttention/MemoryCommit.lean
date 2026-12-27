import Kernels.SparseAttention.MemoryProgram
import Kernels.SparseAttention.MemoryEnter

/-! # Commit issues have an earlier tcgen05 after-fence

This uses only the prefix ending at the issue. In particular it
neither assumes that a later wait succeeds nor that the allocation
lifetime has already been established. -/

namespace Lachesis.SparseAttention.Memory
open Front

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {i w p I : Nat} {e : H.E} {r : Rec} {tick : Option MbOp} {s : Cursor}
    {runs : Thread k → List Rec}

private def Commit (r : Rec) := ∃ st, r.own[0]? = some st ∧ Ev.issue .commit ∈ st

private theorem Matrix.committed (site : Matrix t w p I s tick r) (h : Commit r) :
    s.seen = true ∧ ∃ o n, s.mark = some (.wait o n) ∧ Bank.Cell o := by
  cases site with
  | commit cell _ => exact ⟨rfl,_,_,rfl,cell⟩
  | load _ ev =>
    obtain ⟨_,_,_,_,rfl⟩ := ev
    simp [Commit,tileRec] at h
  | copy _ ev =>
    obtain ⟨_,_,_,_,rfl⟩ := ev
    simp [Commit] at h
  | rotary _ _ ev | main _ _ _ ev | product _ _ _ ev =>
    obtain ⟨_,_,_,_,rfl⟩ := ev
    simp [Commit,Layout.record,Lachesis.Mma.issue] at h

private theorem Lane.not_commit (site : Lane t w I s r) (h : Commit r) : False := by
  cases site with
  | score _ _ ev | scaleIn _ _ _ ev | finalIn _ ev =>
    obtain ⟨_,_,_,_,_,_,rfl⟩ := ev
    simp [Commit] at h
  | prob _ _ _ ev | scaleOut _ _ _ _ ev =>
    obtain ⟨_,_,_,_,rfl⟩ := ev
    simp [Commit] at h
  | finalOut _ _ _ _ _ ev =>
    obtain ⟨_,_,_,_,_,_,rfl⟩ := ev
    simp [Commit] at h
  | send _ _ _ _ ev =>
    obtain ⟨_,_,_,_,rfl⟩ := ev
    simp [Commit,storeRec] at h

private theorem committed (site : Data runs t s tick r) (h : Commit r) :
    s.seen = true ∧ ∃ o n, s.mark = some (.wait o n) ∧ Bank.Cell o := by
  rcases site with ⟨_,_,_,_,_,_,site⟩|⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,ev⟩|
    ⟨_,_,_,_,_,_,_,_,_,_,_,_,ev⟩|⟨_,_,_,_,_,_,site⟩
  · exact site.committed h
  · obtain ⟨_,_,_,_,rfl⟩ := ev
    simp [Commit,tileRec] at h
  · obtain ⟨_,_,_,_,rfl⟩ := ev
    simp [Commit] at h
  · exact (site.not_commit h).elim

theorem wait_of {m n o stage : Nat} {y : Ev Loc} (clock : Bank.Clock H)
    (tick : H.AtTick t m (.wait o n)) (later : H.X.ev e = .own t (t,i) stage y)
    (lt : m < i) : ∃ u v, H.X.ev u = .own t (t,m) 1 (CLC.waited t.1 o n v) := by
  obtain ⟨r,hr,tag,_⟩ := clock.tag tick
  cases tag with
  | @wait _ _ x v _ =>
    have own : ownAt H.runs t m 1 0 = some (CLC.waited t.1 o n v) := by rw [own_at hr]; rfl
    obtain ⟨u,he⟩ := H.earlier later (.inl lt) own
    exact ⟨u,v,he⟩

theorem commit_after (clock : Bank.Clock H)
    (head : H.X.ev e = .own t (t,i) 0 (.issue .commit)) :
    ∃ f j, H.start t < j ∧ j < i ∧ H.X.ev f = .own t (t,j) 0 (.fence .tcAfter) ∧
      ∃ u m y, H.start t ≤ m ∧ m < j ∧ H.X.ev u = .own t (t,m) 1 y ∧ H.X.tcgen05 u = false := by
  obtain ⟨_,j,idx,own⟩ := H.own head
  cases idx
  obtain ⟨r,hr,hm⟩ := Option.bind_eq_some_iff.mp own
  obtain ⟨st,hs,hx⟩ := Option.bind_eq_some_iff.mp hm
  obtain ⟨_,script⟩ := H.scripts t
  obtain ⟨_,_,_,_,_,path,node⟩ := script.locate (H.past_of head) hr (by rintro rfl; simp at hs)
  rcases classify H.setup (H.setup.tasks_jobs H.issued.2.2 t.1) path node with quiet|site
  · exact (quiet.noCommit _ hs (List.mem_of_getElem? hx)).elim
  obtain ⟨seen,o,n,mark,cell⟩ := committed site ⟨_,hs,List.mem_of_getElem? hx⟩
  obtain ⟨m,f,l,tick,lo,hi,hf⟩ := (entered path).event mark seen head
  obtain ⟨u,v,hu⟩ := wait_of clock tick hf lo
  have low := clock.later (H.past_of hu) tick cell
  exact ⟨f,l,by omega,hi,hf,u,m,_,low,lo,hu,by rw [Exec.tcgen05,hu]; rfl⟩

end Lachesis.SparseAttention.Memory
#print axioms Lachesis.SparseAttention.Memory.commit_after
