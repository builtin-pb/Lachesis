import Kernels.FA4Backward.Main.ForwardExact
import Kernels.FA4Backward.Main.LifeWait
import Proofs.Kit.Faults

/-! # Completion events in the restriction of a stall

A paired commit has two own events of the very same type at
the same stage. Covered by itself need not distinguish them.
If one is done, both are done. A nonblocking sibling requires
exactly the same predecessors and launch dependencies. Then
the closure of HangAt includes the unit of each. -/

namespace Lachesis.Backward.Main.Forward
open Front Setup Script Named Exec

set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

variable {S : Launches} {D : Setup S} {σ : Stall S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {i j n k m r p c : Nat} {b : Bool}

variable {v : Val} {f : List Place} {op : AsyncOp} {upd : Upd} {rec : Record}

theorem member_at (h : Active D t) (same : Pulse.base c = Pulse.base (block t))
    (hw : i < 16) (hl : j < 32) :
    ∃ u, Active D u ∧ block u = c ∧ warp u = i ∧ lane u = j ∧ work D u = work D t := by
  obtain ⟨u,hu,anchor,located⟩ := Life.peer h same (i:=32*i+j) (by omega)
  refine ⟨u,hu,anchor,by unfold warp; omega,by unfold lane; omega,?_⟩
  exact Life.work_eq D (by rw [anchor]; exact same)

theorem chosen_at (h : Active D t) (same : Pulse.base c = Pulse.base (block t))
    (hw : i < 16) :
    ∃ u, Active D u ∧ block u = c ∧ warp u = i ∧ lane u = leader D u ∧ work D u = work D t := by
  obtain ⟨v,hv,cv,wv,_,ev⟩ := member_at h same hw (show 0 < 32 by decide)
  obtain ⟨u,⟨sw,e⟩,_⟩ := hv.leader_unique
  exact ⟨u,⟨sw.1.symm.trans hv.launch⟩,sw.2.1.symm.trans cv,
    sw.2.2.symm.trans wv,e,(work_eq D sw.2.1.symm).trans ev⟩

theorem covered_issue (before : σ.Earlier 1) (h : Active D t) (cov : σ.H.Covered t i)
    (hit : ownAt σ.runs t i 0 k = some (.issue op)) {e : σ.E}
    (ev : σ.X.ev e = .own t (t,i) 0 (.issue op)) : σ.D e := by
  obtain ⟨a,prior⟩ := cov hit
  have done := σ.hp.own_iff.mp prior
  have issued : σ.X.IsThread a.val := ⟨_,_,_,_,done⟩
  have free := σ.free D (k:=1) (fun u lt => (before u lt).2) h.launch
    (show σ.X.thOf e = some t by simp [thOf,ev])
  by_contra bad
  obtain ⟨_,b,wait,rfl|ord⟩ := ((σ.hang.2.1.2 e ⟨_,_,_,_,ev⟩).mp bad).resolve_right free
  · have blk := wait.2.1
    simp [blocks,acc?,ev] at blk
  obtain ⟨y,l,l',s,s',x,x',past,here,lt⟩ := ord
  cases here.symm.trans ev
  exact (σ.hang.2.1.2 _ issued).mpr (.inl ⟨σ.hang.2.1.1.1 _ issued a.property,b,wait,
    .inr ⟨_,_,_,_,_,_,_,past,done,lt⟩⟩) a.property

theorem completed (before : σ.Earlier 1) (h : Active D t)
    (hr : (σ.H.runs t)[i]? = some rec) (cov : σ.H.Covered t i)
    (here : (rec.own[0]?).bind (·[k]?) = some (.issue op))
    (sig : (rec.unit[k]?).bind (·[j]?) = some (.signal f upd v)) :
    ∃ o a, σ.H.X.ev o = .own t (t,i) 0 (.issue op) ∧
      σ.H.X.ev a = .unit o (.signal f upd v) := by
  have hit : ownAt σ.runs t i 0 k = some (.issue op) := by
    change ownAt σ.H.runs t i 0 k = _
    rw [ownAt,hr]
    exact here
  obtain ⟨a,o,⟨fp,op'⟩,unit,ev,name,eq⟩ := σ.hx.unit_event hr sig hit
  have done := covered_issue before h cov hit ev
  have da := σ.hang.2.2.1 a o done (by simp [issueOf,unit])
  cases op' <;> simp [Access.signal,Op.mapR] at eq
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := eq
  obtain ⟨_,took⟩ := σ.hp.unit_rmw (x:=⟨a,da⟩) unit
  exact ⟨⟨o,done⟩,⟨a,da⟩,σ.hp.own_iff.mpr ev,took⟩

end Lachesis.Backward.Main.Forward
#print axioms Lachesis.Backward.Main.Forward.completed
