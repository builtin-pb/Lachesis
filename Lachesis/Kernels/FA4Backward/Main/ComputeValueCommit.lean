import Kernels.FA4Backward.Main.LoadReadSignal
import Kernels.FA4Backward.Main.ComputeValueTouch
import Kernels.FA4Backward.Handoff

/-! # Paired commit followed by a wait and an after-fence

The commit is issued in the even CTA. The nominated signal of the
multicast is performed at the receiving barrier, so the very same
proof gives the waiter's observation on either rank. -/

namespace Lachesis.Backward.Main
open Front Setup Exec

set_option maxHeartbeats 1400000
set_option maxRecDepth 12288

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {o c s q f a w e : H.E} {p i j k m n : Nat} {v z : Val} {odd : Bool}
  {W : Type} {P : Ring.Plan W H.E} {mode : W → Nat → Ring.Mode}
  {word : W} {step slot phase : Nat}

theorem report_strength {rd : Rd} (h : Active D u)
    (own : H.X.ev c = .own t (t,i) 0 (.issue .commit))
    (sig : H.X.ev s = .unit c (.signal (sharedBytes (block u) p 8) (.mb 1 0) v))
    (wait : H.X.ev q = .own u (u,j) 1 (.acc ⟨sharedBytes (block u) p 8,
      .read (.strong rd .cluster) (.wait (.parity odd)) z⟩)) :
    H.X.MorallyStrong s q := by
  classical
  have place : H.X.ctaOf s = (1,block u) := by
    refine (Load.shared_unit D own sig ?_ ?_).1
    · intro l hl
      obtain ⟨b,_,rfl⟩ := mem_sharedBytes.mp hl
      exact ⟨p+b,rfl⟩
    exact List.ne_nil_of_mem (List.mem_of_getElem? (sharedBytes_get (c:=block u) (p:=p)
      (show 0 < 8 by decide)))
  obtain ⟨_,_,_,_,_,ct,_⟩ := H.graph
  refine MorallyStrong.of_strong ?_ ?_ ?_ ?_ ?_ ?_
  · simp [strong,scope?,acc?,sig,Access.signal,Op.scope?]
  · simp [strong,scope?,acc?,wait,Op.scope?]
  · rw [place,ctaOf_own wait,ct]
    exact Prod.ext h.launch.symm rfl
  · rw [Ring.Plan.Protocol.object_proxy (a:=s) ((obj_unit sig).trans rfl),proxy_own wait]
  · exact (fp_unit sig).trans (fp_own wait).symm
  exact (Exec.address_unit sig).trans (Exec.address_own wait).symm

private theorem completion_seen {rd : Rd} {op : AsyncOp}
    (h : Active D u)
    (issue : H.X.ev o = .own t (t,n) 0 (.issue op)) (tracked : op.committed = true)
    (body : H.X.IssueEdge o w)
    (own : H.X.ev c = .own t (t,i) 0 (.issue .commit)) (ni : n < i)
    (sig : H.X.ev s = .unit c (.signal (sharedBytes (block u) p 8) (.mb 1 0) v))
    (wait : H.X.ev q = .own u (u,j) 1 (.acc ⟨sharedBytes (block u) p 8,
      .read (.strong rd .cluster) (.wait (.parity odd)) z⟩))
    (proto : P.Protocol mode H.X) (pay : P.arr word phase slot s)
    (ask : P.wait word step q) (prior : phase < step) :
    H.X.CompletedBy w s ∧ H.X.Obs s q ∧ (H.X.rel s → H.X.acq q → H.X.Sync s q) := by
  obtain ⟨x,hx,_,heard⟩ := ((proto.good H.ok q).wait ask).reached phase prior slot (proto.bounds pay)
  have eq := proto.unique hx pay
  subst x
  exact ⟨Exec.Issued.reported (a:=op) (i:=o) ⟨body.2,by rw [asyncOp,issue]⟩
    body.1 tracked (H.po issue own (.inl ni)) (by rw [asyncOp,own])
    (by rw [issueOf,sig]),heard (report_strength h own sig wait)⟩

theorem committed {op : AsyncOp}
    (h : Active D u)
    (issue : H.X.ev o = .own t (t,n) 0 (.issue op)) (tracked : op.committed = true)
    (body : H.X.IssueEdge o w)
    (own : H.X.ev c = .own t (t,i) 0 (.issue .commit)) (ni : n < i)
    (sig : H.X.ev s = .unit c (.signal (sharedBytes (block u) p 8) (.mb 1 0) v))
    (wait : H.X.ev q = .own u (u,j) 1 (.acc ⟨sharedBytes (block u) p 8,
      .read (.strong .acquire .cluster) (.wait (.parity odd)) z⟩))
    (proto : P.Protocol mode H.X) (pay : P.arr word phase slot s)
    (ask : P.wait word step q) (prior : phase < step) :
    H.X.ReportedTo w q := by
  obtain ⟨done,obs,sync⟩ := completion_seen h issue tracked body own ni sig wait proto pay ask prior
  exact ⟨s,done,Obs.path H.ok obs (sync (by simp [Exec.rel,acc?,sig,Access.signal,Op.rel])
    (by simp [acq,acc?,wait,Op.mapR,Op.acq]))⟩

/-- The commit's signal is itself a before-fence. Observation by a
relaxed test reaches the following after-fence for tensor memory. -/
theorem committed_fenced {rd : Rd} {op : AsyncOp}
    (h : Active D u)
    (issue : H.X.ev o = .own t (t,n) 0 (.issue op)) (tracked : op.committed = true)
    (body : H.X.IssueEdge o w)
    (own : H.X.ev c = .own t (t,i) 0 (.issue .commit)) (ni : n < i)
    (sig : H.X.ev s = .unit c (.signal (sharedBytes (block u) p 8) (.mb 1 0) v))
    (wait : H.X.ev q = .own u (u,j) 1 (.acc ⟨sharedBytes (block u) p 8,
      .read (.strong rd .cluster) (.wait (.parity odd)) z⟩))
    (proto : P.Protocol mode H.X) (pay : P.arr word phase slot s)
    (ask : P.wait word step q) (prior : phase < step)
    (memory : ∃ l, H.X.In w l ∧ H.X.space l = .tmem)
    (after : H.X.ev f = .own u (u,k) 0 (.fence .tcAfter)) (jk : j < k) :
    H.X.BaseCause w f := by
  obtain ⟨done,obs,_⟩ := completion_seen h issue tracked body own ni sig wait proto pay ask prior
  have tc : H.X.TcSync s f := by
    refine ⟨?_,by simp [tcAfterFence,after],s,q,.inl rfl,obs,?_,H.po wait after (.inl jk)⟩
    · simp [tcBeforeFence,issueOf,sig,asyncOp,own]
    rw [blocks,acc?,wait]
    rfl
  exact ⟨s,.single (.inl done),.single (.inr (.inr (.inl ⟨tc,memory⟩)))⟩

theorem from_report {op : AsyncOp}
    (reported : H.X.BaseCause w f)
    (after : H.X.ev f = .own u (u,k) 0 (.fence .tcAfter))
    (issue : H.X.ev a = .own u (u,m) 0 (.issue op)) (km : k < m)
    (kind : op.tcgen05 = true) (body : H.X.IssueEdge a e) : H.X.BaseCause w e := by
  have head : H.X.BasePath f a := CausalPo.base (.of (H.po after issue (.inl km))
    (.inl (by simp [tcgen05,after,issue,kind])))
  exact reported.path (head.trans (IssueEdge.base body))

theorem Touch.cell {r d : Nat} (D : Setup S) (a : Touch H e (some 1,.cell i r d)) :
    ∃ l, H.X.In e l ∧ H.X.space l = .tmem :=
  ⟨_,a.hit,by rw [H.graph.space]; simp [Launches.prog,D.ls,Vars.spaceOf]⟩

end Lachesis.Backward.Main
#print axioms Lachesis.Backward.Main.committed
#print axioms Lachesis.Backward.Main.committed_fenced
#print axioms Lachesis.Backward.Main.from_report
