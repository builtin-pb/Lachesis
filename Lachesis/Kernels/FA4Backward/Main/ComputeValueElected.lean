import Kernels.FA4Backward.Main.ComputeValueIndex
import Kernels.FA4Backward.Main.ComputeValueChain
import Kernels.FA4Backward.Bounded

/-! # The records of the elected lane in the even CTA

All products use the same full-mask election. A single strictly
increasing position map indexes the entire thread including the
prefix, so even identical repeated opcodes have separate positions. -/

namespace Lachesis.Backward.Main.Issuer
open Front Setup Script

set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {j i k : Nat} {pos : Nat → Nat} {p : Product t}

structure Elected (D : Setup S) (H : History S) (t : S.Thread) (pos : Nat → Nat) : Prop where
  active : Active D t
  even : block t%2 = 0
  role : warp t = 12
  elect : lane t = leader D t
  index : ∃ log, (schedule (actions D) (finish D) t).Positions t 0 (H.runs t)
    (actions D t) log pos

theorem sender (h : Active D u) (all : S.prog.Executes H.runs H.X)
    (hc : S.prog.Complete H.runs) :
    ∃ t pos, block t = block u - block u%2 ∧ Elected D H t pos := by
  obtain ⟨v,⟨hv,clu,rank,tidEq⟩,_⟩ := D.rank_thread (t:=u) h.launch (by decide : 0 < 2)
    (by decide : 384 < 512)
  rw [D.main u h.launch,D.main_rank] at rank
  rw [D.main u h.launch,(D.main_even _).1,(D.main_even _).1] at clu
  have cta : block v = block u - block u%2 := by omega
  have role : warp v = 12 := by unfold warp; rw [tidEq]
  obtain ⟨t,⟨⟨lt,bt,wt⟩,e⟩,_⟩ := Active.leader_unique (D:=D) (t:=v) ⟨hv⟩
  have active : Active D t := ⟨lt.symm.trans hv⟩
  obtain ⟨_,pos,_,path⟩ := Main.complete all hc active
  exact ⟨t,pos,bt.symm.trans cta,active,(congrArg (·%2) bt.symm).trans rank,
    wt.symm.trans role,e,_,path⟩

def site (D : Setup S) (t : S.Thread) (k : Nat) :=
  (prologue D t).length + (1 + ((start t).length + k))

theorem Elected.action (h : Elected D H t pos) {a : Act} (hit : (products D t)[k]? = some a) :
    (actions D t)[site D t k]? = some a := by
  rw [site,issuer_path D h.role,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
    Nat.add_comm 1,List.getElem?_cons_succ,program,Issuer.leg,ite_eq_left h.even,List.append_assoc,
    List.append_assoc,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
    List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).1,hit]

theorem Elected.record (h : Elected D H t pos) (hit : (products D t)[k]? = some (.mma p)) :
    ∃ u v, (H.runs t)[pos (site D t k)]? = some (p.record u v) := by
  obtain ⟨_,path⟩ := h.index
  obtain ⟨_,_,atRun,form,_⟩ := path.seen _ _ (h.action hit)
  obtain ⟨u,v,rfl⟩ := form.1.1
  exact ⟨u,v,atRun⟩

noncomputable def Elected.chunk (h : Elected D H t pos) (all : S.prog.Executes H.runs H.X)
    (hj : j < 2) (hit : (products D t)[k]? = some (.mma p)) (ready : p.Ready) :
    Product.Issued D H j :=
  let r := h.record hit
  let u := r.choose
  let v := r.choose_spec.choose
  let unit := Product.observed all r.choose_spec.choose_spec hj
  ⟨t,p,pos (site D t k),u,v,unit.choose,h.active,ready,unit.choose_spec⟩

theorem Elected.ordered (h : Elected D H t pos) (le : i < k) :
    pos (site D t i) < pos (site D t k) := by
  obtain ⟨_,path⟩ := h.index
  exact path.mono (by unfold site; omega)

end Lachesis.Backward.Main.Issuer
#print axioms Lachesis.Backward.Main.Issuer.sender
#print axioms Lachesis.Backward.Main.Issuer.Elected.chunk
