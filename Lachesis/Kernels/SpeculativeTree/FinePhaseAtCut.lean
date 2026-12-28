import Kernels.SpeculativeTree.ChunkRoute
import Kernels.SpeculativeTree.FinePhaseQuiet
import Kernels.SpeculativeTree.FinePhaseLoad
import Kernels.SpeculativeTree.FinePhaseWindows
import Kernels.SpeculativeTree.FinePhaseRegular
import Kernels.SpeculativeTree.PhaseMove

/-! # Only a read or rendezvous can limit the preferred prefix -/

namespace Lachesis.SpeculativeTree.Fine
open Front Flow Warp
variable {S : Launches} {n : Nat} {calls : Nat → Batch}
  {H : History S programs n calls} {t : S.Thread}
  {r : Record} {fp : List Location} {v : Val} (Q : Follow H t)

theorem Follow.first
    (hr : (H.runs t)[Q.lane.cut]? = some r) :
    (∃ l o a, (r.own[0]?).bind (·[0]?) = some (.meet l o a)) ∨ ∃ fp v, WeakHead r fp v := by
  by_contra! h
  have quiet : Quiet r := ⟨h.1,h.2⟩
  apply Q.lane.short (Q.lane.short_lt Q.walk (List.getElem?_eq_some_iff.mp hr).1) _ hr
  refine ⟨?_,?_,Q.d.quiet quiet _⟩
  · rintro _ _ _ _ _ _ _ rfl; exact (quiet.2 _ _ rfl).elim
  rintro _ _ _ rfl; exact quiet.1 _ _ _ rfl

theorem Follow.replies (ht : t.1.val%3 = 2)
    (hr : (H.runs t)[Q.lane.cut]? = some r) (hit : WeakHead r fp v)
    (sup : Dispatch.Supplied (S:=S) t.1 r) :
    ∃ ls u w, r = readVec ls .weak u ∧ Q.lane.recd Q.lane.cut = readVec ls .weak w ∧
      (Q.lane.cut,readVec ls .weak w) ∈ (Q.d.plan (calls (t.1.val/3)) t).events ∧
      r ≠ readVec ls .weak w := by
  have lt := Q.lane.short_lt Q.walk (List.getElem?_eq_some_iff.mp hr).1
  have ne : Q.lane.recd Q.lane.cut ≠ r := by
    intro eq
    rcases (Q.walk.path.at_step (Nat.zero_le _) lt).2 with empty|mem
    · rw [←eq,empty] at hit; cases hit
    rw [eq] at mem
    obtain ⟨st,hs,ha⟩ := Option.bind_eq_some_iff.mp hit
    have ok := (Q.inputs ht mem le_rfl
      (List.mem_flatten.mpr ⟨st,List.mem_of_getElem? hs,List.mem_of_getElem? ha⟩)
      ⟨rfl,Bool.false_ne_true,.inr ⟨_,rfl⟩⟩).2.1
    apply Q.lane.short lt _ hr
    refine ⟨sup,?_,ok⟩
    rintro _ _ _ he; rw [he] at hit; cases hit
  obtain ⟨z,val⟩ := (Q.lane.boundary lt _ hr).resolve_left ne
  obtain ⟨ls,u,w,e,g⟩ := hit.same H val (Q.lane.toTrack.valid ⟨_,_,val⟩)
  refine ⟨ls,u,w,e,g,?_,g ▸ Ne.symm ne⟩
  rcases (Q.walk.path.at_step (Nat.zero_le _) lt).2 with empty|mem
  · cases empty.symm.trans g
  rwa [←g]

theorem Follow.not_bar (ht : t.1.val%3 = 2) :
    ¬H.barAt t Q.lane.cut := by
  rintro ⟨pc,m,v,hr⟩
  have lt := Q.lane.short_lt Q.walk (List.getElem?_eq_some_iff.mp hr).1
  obtain ⟨_,good,⟨z,hz⟩,_,_,off⟩ := Meet.boundary
    (Q.lane.scheduled Q.walk (Q.regular ht) (fun _ => True)) trivial hr
    (l:=(S.prog.env t).meet full m) (o:=⟨pc,0⟩) (ins:=v.ins) ⟨0,0,rfl⟩
  obtain ⟨g,op,line,_⟩ := stepFacts hz
  obtain ⟨tag,label⟩ := Phase.arrived H line (.inl hz)
  obtain rfl := of_decide_eq_true tag
  have guard : g = none := by
    rcases Meet.line H line with same|no|no
    · exact (Prod.mk.inj same).1
    all_goals contradiction
  subst g
  have bar : Meet.IsBar (S:=S) t pc := by rw [Meet.IsBar,←label]; exact line
  apply Q.lane.short lt _ hr
  refine ⟨?_,?_,(Q.scheduled lt off).2.replies _ _ _ _ (by rfl) good.1 rfl ?_⟩
  · intro _ _ _ _ _ _ _ he; cases he
  · intro _ _ _ he; cases he
  intro f hf
  exact (free H ht hf ((congrArg (Meet.IsBar (S:=S) t) good.1).mp bar)).elim

end Lachesis.SpeculativeTree.Fine
