import Kernels.FA4Backward.Main.ComputeValueNotify
import Kernels.FA4Backward.Main.NamedPosition

/-! # Extracting local publication events in complete logs -/

namespace Lachesis.Backward.Main.Pulse.Evidence
open Front Setup Exec Script
open private Named.count from Kernels.FA4Backward.Main.NamedPosition

set_option maxHeartbeats 1200000
set_option maxRecDepth 12288

variable {S : Launches} {D : Setup S} {H : History S} {pos : S.Thread → Nat → Nat}
  {P : Ring.Plan Word H.E} {t : S.Thread} {i pc : Nat} {a : Act} {f : Fence}
  (path : Evidence D H pos P) (all : S.prog.Executes H.runs H.X)
  (hc : S.prog.Complete H.runs) (h : Active D t)

include path all hc h

theorem stamp (ha : (actions D t)[i]? = some a) :
    ∃ r, (H.runs t)[pos t i]? = some r ∧ shape t a (Named.slot D t i) r ∧ answer t a r := by
  obtain ⟨_,_,index⟩ := (path.emb h).finish (Main.complete all hc h)
  obtain ⟨r,_,hr,sh,yes⟩ := index.seen _ _ ha
  refine ⟨r,hr,?_,yes⟩
  rw [Named.slot,← Named.count D t]
  exact sh.1

theorem fence (ha : (actions D t)[i]? = some (fixed ⟨[[.fence f]],[]⟩)) :
    ∃ e, H.X.ev e = .own t (t,pos t i) 0 (.fence f) := by
  obtain ⟨_,hr,⟨rfl,_⟩,_⟩ := path.stamp all hc h ha
  apply all.own_event (j:=0)
  rw [ownAt,hr]; rfl

theorem transfer {b : Bool} (ha : (actions D t)[i]? = some (.tcWait t pc b)) :
    ∃ e, H.X.ev e = .own t (t,pos t i) 2 (.asyncWait (.tc b)) := by
  obtain ⟨r,hr,sh,yes⟩ := path.stamp all hc h ha
  have pass : r.fails = false := yes _ rfl
  obtain ⟨⟨u,rfl⟩,_⟩ := sh
  have ok := (sync_pass (t:=t) (m:=Named.slot D t i) (pc:=pc) (x:=0) (u:=u) (ord:=false)
    (test:=true) (after:=[[.asyncWait (.tc b)]]) (by simp [Simple])).mp pass
  simp only [sync,ok,↓reduceIte] at hr
  apply all.own_event (j:=0)
  rw [ownAt,hr]; rfl

theorem joined (ha : (actions D t)[i]? = some (.warpBarrier t pc)) :
    ∃ u, (H.runs t)[pos t i]? = some
      ⟨syncEvs (S.prog.env t) {pc:=pc,meets:=Named.slot D t i} full 0 true u,[]⟩ := by
  obtain ⟨r,hr,sh,yes⟩ := path.stamp all hc h ha
  have pass : r.fails = false := yes _ rfl
  obtain ⟨⟨u,rfl⟩,_⟩ := sh
  have ok := (sync_pass simple_empty).mp pass
  simp only [sync,ok,↓reduceIte,List.append_nil] at hr
  exact ⟨u,hr⟩

end Lachesis.Backward.Main.Pulse.Evidence
#print axioms Lachesis.Backward.Main.Pulse.Evidence.joined
#print axioms Lachesis.Backward.Main.Pulse.Evidence.transfer
#print axioms Lachesis.Backward.Main.Pulse.Evidence.fence
