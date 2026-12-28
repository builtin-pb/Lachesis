import Kernels.FA4Backward.Main.ComputeValueDrain

/-! # Completion before a later instruction in a partial log -/

namespace Lachesis.Backward.Main.Tensor
open Front Setup Exec

set_option maxRecDepth 16000
set_option maxHeartbeats 1400000

variable {S : Launches} {D : Setup S} {H : History S} {e f : H.E} {t : S.Thread}
  {d i g n k m pc s : Nat} {pos : S.Thread → Nat → Nat} {b : Bool}
  {op : AsyncOp} {c r : Nat} {x : Fence}

theorem fence (path : Load.Evidence D H pos) (h : Active D t)
    (past : H.Present t (pos t m)) (lt : k < m)
    (hit : (actions D t)[k]? = some (fixed ⟨[[.fence x]],[]⟩)) :
    ∃ f, H.X.ev f = .own t (t,pos t k) 0 (.fence x) := by
  have early := (path.emb h).mono lt
  obtain ⟨_,_,hr,⟨⟨rfl,_⟩,_⟩,_⟩ := (path.emb h).prior past early hit
  exact past.before early (show ownAt H.runs t (pos t k) 0 0 = some (.fence x) by rw [ownAt,hr]; rfl)

theorem wait (path : Load.Evidence D H pos) (h : Active D t)
    (past : H.Present t (pos t m)) (lt : k < m)
    (hit : (actions D t)[k]? = some (.tcWait t pc b)) :
    ∃ w, H.X.ev w = .own t (t,pos t k) 2 (.asyncWait (.tc b)) := by
  have early := (path.emb h).mono lt
  obtain ⟨r,mt,hr,hs,yes⟩ := (path.emb h).prior past early hit
  have pass : r.fails = false := yes _ rfl
  obtain ⟨⟨u,rfl⟩,_⟩ := hs.1
  have ok := (sync_pass (t:=t) (m:=mt) (pc:=pc) (x:=0) (u:=u) (ord:=false)
    (test:=true) (after:=[[.asyncWait (.tc b)]]) (by simp [Simple])).mp pass
  simp only [sync,ok,↓reduceIte] at hr
  exact past.before early (show ownAt H.runs t (pos t k) 2 0 = some (.asyncWait (.tc b))
    by rw [ownAt,hr]; rfl)

theorem Drain.before (a : Drain D t n b k)
    (path : Load.Evidence D H pos) (h : Active D t)
    (past : H.Present t (pos t m)) (lt : k+1 < m)
    (work : Product.Work H t (pos t n) (if b then .tcSt else .tcLd) e)
    (num : H.X.obj e = false) :
    ∃ f, H.X.ev f = .own t (t,pos t (k+1)) 0 (.fence .tcBefore) ∧ H.X.BaseCause e f := by
  obtain ⟨⟨j,_,lo,le,pw⟩,pf⟩ := a
  obtain ⟨o,issued,effect⟩ := work
  obtain ⟨w,hw⟩ := wait path h past (by omega : j < m) pw
  obtain ⟨f,hf⟩ := fence path h past lt pf
  exact ⟨f,hf,released issued ⟨num,effect⟩ hw hf ((path.emb h).mono lo)
    ((path.emb h).mono (by omega))⟩

theorem Data.local_close (a : Data D H pos c r d e t n op)
    (path : Load.Evidence D H pos) (notMma : op.committed = false)
    (last : FreeCells D H pos c f) : H.X.BaseCause e f := by
  obtain ⟨hw,owner,b,k,rfl,drain⟩ := a.label.drained a.active notMma
  obtain ⟨z,v,stop,late⟩ := before_free (fun _ ht => path.emb ht) path.proto
    a.active a.label.after.2.1 (owner.symm ▸ last)
  have lt := fence_before_close a.active hw drain.2
  obtain ⟨u,hu,early⟩ := drain.before path a.active ⟨_,_,_,stop⟩ lt a.work a.payload.1.1
  have via := path_plain (H.po hu stop (.inl ((path.emb a.active).mono lt)))
    (.inr ⟨_,_,_,hu⟩) (by simp [tcgen05,stop,Named.arrive])
  exact early.path (via.trans late)

end Lachesis.Backward.Main.Tensor
#print axioms Lachesis.Backward.Main.Tensor.Data.local_close
