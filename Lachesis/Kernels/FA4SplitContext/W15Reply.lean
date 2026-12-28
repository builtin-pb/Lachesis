import Kernels.FA4SplitContext.W15Lane
import Kernels.FA4SplitContext.W15Role

/-! # Warp replies in a forward history

Only peers in the same warp can make offers to this instruction.
At a visible rejection, a conflicting offer must already be present. -/

namespace Lachesis.FA4SplitContext.W15
open Front Exec Prepare

variable {c : Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {m pc i : Nat} {values : Nat → Nat}

theorem reply (F : Frame H) (ht : t.1.val = 1)
    (sel : Combine.Selected H t m pc values) {r}
    (at_ : (H.runs t)[i]? = some r) (shape : Report (S.prog.env t) m pc values r)
    (vis : H.Visible t i r) : heard pc values r := by
  obtain ⟨ins,first,rest⟩ := shape
  intro l o got hg
  obtain ⟨_,_,eq⟩ := Ev.meet.inj (Option.some.inj (hg.symm.trans first))
  subst got
  have here : ownAt H.runs t i 0 0 = some (.meet ((S.prog.env t).meet full m)
      ⟨pc,values (S.prog.env t).lane⟩ ins) := by rw [ownAt,at_]; exact first
  rcases rest with ⟨_,v,wait⟩ | ⟨fail,bad⟩
  · obtain ⟨e,ev⟩ := vis (k:=1) (j:=0) wait
    rw [(Tile.units H ht).1] at ev
    intro j
    obtain ⟨u,a,b,k,sm,y,o,ans,hu,hb,hw,laneEq,ha,hx⟩ := lane_joined H ht ev j
    have got := (H.issued.2.1 _ _ _ _ _ _ _ here j o).mpr ⟨u,b,k,0,ans,hx,laneEq⟩
    rw [sel hu hb hw hx ⟨a,_,_,ha⟩,laneEq] at got
    exact got
  exfalso
  rcases F.mode with all | refused
  · apply bad
    intro j x hx
    obtain ⟨u,b,k,d,ans,hit,laneEq⟩ := (H.issued.2.1 _ _ _ _ _ _ _ here j x).mp hx
    obtain ⟨hu,hb,hw⟩ := Combine.peer (H:=H) (t:=t) hit
    obtain ⟨a,h⟩ := all u hit
    rw [sel hu hb hw hit ⟨a,_,_,h⟩,laneEq]
  · exact refused _ _ _ (at_.trans (congrArg some fail)) (vis (k:=0) (j:=0) first)

end Lachesis.FA4SplitContext.W15

#print axioms Lachesis.FA4SplitContext.W15.reply
