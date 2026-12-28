import Kernels.SpeculativeTree.ChunkFinalGate
import Kernels.SpeculativeTree.Pending
import Kernels.SpeculativeTree.ChunkReplies

/-! # An observed event validates the earlier warp tables

At a stall only completed events are admitted. The successful wait of
a covered meeting itself supplies a completed arrival for each peer.
This gives all records before that peer's offer without assuming that
the peer's entire run is present. -/
namespace Lachesis.SpeculativeTree
open Front Warp
open AllReduce.Meet (advance through)
variable {S : Launches} {n : Nat} {calls : Nat → Batch}
    {H : History S programs n calls} {t : S.Thread}
    {sites : Meet.Sites} {cap : Nat → Prop}

namespace Meet
theorem observed (P : ∀ t, Gate H t)
    (launch cta warpId : Nat) (h : H.Ready)
    (down : ∀ i j, i ≤ j → cap j → cap i)
    (plans : ∀ t : S.Thread, t.1.val = launch → t.2.1.val = cta → Gate.Scheduled sites cap (P t))
    (ok : ∀ t : S.Thread, t.1.val = launch → t.2.1.val = cta → t.2.2.val/32 = warpId →
      cap ((P t).state (P t).cut).meets →
      Chunk.Covered H t (P t).cut → (P t).cut < (H.runs t).length → Bad P t)
    (m : Nat) (t : S.Thread) (ht : t.1.val = launch) (ct : t.2.1.val = cta)
    (wt : t.2.2.val/32 = warpId)
    (num : ((P t).state (P t).cut).meets = m) (hc : cap m)
    (seen : Chunk.Covered H t (P t).cut) (short : (P t).cut < (H.runs t).length) : False := by
  rcases h with full|nr
  · have done := complete_prefix P launch cta warpId (fun u _ => full u) down plans
      (fun u hu cu wu c => ok u hu cu wu c (fun _ _ _ e => full u e)) m t ht ct wt num hc
    exact short.ne done
  induction m using Nat.strong_induction_on generalizing t with
  | ind m ih =>
    obtain ⟨r,l,o,ins,hr,hit,bad⟩ := ok t ht ct wt (num.symm ▸ hc) seen short
    obtain ⟨hl,_,_,post,_⟩ := boundary (plans t ht ct) (num.symm ▸ hc) hr
      (l:=l) (o:=o) (ins:=ins) ⟨0,0,hit⟩
    rw [num] at hl
    have offered : ownAt H.runs t (P t).cut 0 0 = some (.meet l o ins) := by
      rw [ownAt,hr]; exact hit
    have refuse : r ≠ refused l o ins := by
      intro eq
      exact nr t _ _ _ _ (hr.trans (congrArg _ eq)) (seen offered)
    apply bad (post.covered (H:=H) seen hr hit hl refuse).1
    intro q
    obtain ⟨sem,v,μ,wait,m',loc⟩ := (post l o ins ⟨0,0,hit⟩).2.1 refuse
    have eq := loc.symm.trans hl
    simp only [History.meet,Prod.mk.injEq,Loc.meet.injEq] at eq
    obtain rfl : μ = full := eq.2.2.2.1
    rw [H.peers] at wait
    obtain ⟨e,he⟩ := seen (k:=1) (j:=0)
      (x:=.acc ⟨[l],.read sem (.wait (.reached 32)) v⟩) (by rw [ownAt,hr]; exact wait)
    rw [hl] at he
    obtain ⟨u,_,b,_,_,x,y,hk,hc',hw,lane,arr,ho⟩ := H.lane_joined he q
    rw [← hl] at ho
    have lane' : (S.prog.env u).lane = q := Fin.ext (by simpa [Env.lane,History.env_tid] using lane)
    have sent := (H.issued.2.1 t _ _ _ _ _ _ offered q x).mpr ⟨u,b,0,0,y,ho,lane'⟩
    obtain ⟨r',hb,hx⟩ := Option.bind_eq_some_iff.mp ho
    have len := (List.getElem?_eq_some_iff.mp hb).1
    refine ⟨u,Fin.ext hk,hc',hw,lane',?_⟩
    rcases lt_or_ge b (P u).cut with lt|ge
    ·
      refine ⟨b,lt.le,len,x,y,⟨0,0,?_⟩,sent⟩
      rw [Option.some.inj (((P u).agree b lt).symm.trans hb)]
      exact hx
    have hu := hk.trans ht
    have cu := hc'.trans ct
    have wu := hw.trans wt
    have ul : l = (S.prog.env u).meet full m := by rw [hl,History.meet,History.meet,hk,hc',hw]
    obtain ⟨w,tail⟩ := (P u).suffix
    have at_b : ((H.runs u).drop (P u).cut)[b-(P u).cut]? = some r' := by
      rw [List.getElem?_drop,Nat.add_sub_of_le ge]; exact hb
    obtain ⟨_,_,pre,step',_⟩ := issues_at tail at_b
    obtain ⟨_,el,-⟩ := advance step' (l:=l) (o:=x) (ins:=y) ⟨0,0,hx⟩
    have tag := el.symm.trans ul
    simp only [History.meet,Prod.mk.injEq,Loc.meet.injEq] at tag
    have le := (through pre).trans_eq tag.2.2.2.2
    have cut := down _ _ le hc
    rcases ge.eq_or_lt with eqcut|gt
    · subst b
      obtain ⟨_,_,_,_,a,off⟩ := boundary (plans u hu cu) cut hb
        (l:=l) (o:=x) (ins:=y) ⟨0,0,hx⟩
      exact ⟨_,le_rfl,len,x,a,off,sent⟩
    have earlier : Chunk.Covered H u (P u).cut :=
      fun _ _ _ hw => H.earlier arr (.inl gt) hw
    have lt := gt.trans len
    obtain ⟨_,l',o',ins',hr',hit',_⟩ := ok u hu cu wu cut earlier lt
    have before := past (P:=P u) hr' (l':=l') (o:=o') (ins:=ins') ⟨0,0,hit'⟩ gt ul ho
    exact (ih _ before u hu cu wu rfl cut earlier lt).elim

end Meet

namespace Fine.Plans
variable (P : Plans H)
theorem observed (ht : t.1.val%3 = 2)
    (regular : ∀ {u : S.Thread} (hu : u.1.val%3 = 2) i,
      i < ((P.atThread u hu).d.plan (calls (u.1.val/3)) u).count →
      Meet.Regular (S:=S) (Fine.sites calls u.2.1.val) u ((P.atThread u hu).lane.recd i))
    (h : H.Ready)
    (cap : Nat → Prop) (down : ∀ i j, i ≤ j → cap j → cap i)
    (ok : ∀ (u : S.Thread) (hu : u.1.val%3 = 2), u.1 = t.1 → u.2.1.val = t.2.1.val →
      u.2.2.val/32 = t.2.2.val/32 →
      let Q := P.atThread u hu
      cap (Q.lane.state Q.lane.cut).meets →
      Chunk.Covered H u Q.lane.cut → Q.lane.cut < (H.runs u).length → P.objection u hu)
    (hc : let Q := P.atThread t ht; cap (Q.lane.state Q.lane.cut).meets)
    (seen : Chunk.Covered H t (P.atThread t ht).lane.cut)
    (short : (P.atThread t ht).lane.cut < (H.runs t).length) : False := by
  have plans (u : S.Thread) (hk : u.1.val = t.1.val) (hb : u.2.1.val = t.2.1.val) :
      Meet.Gate.Scheduled (Fine.sites calls t.2.1.val) cap (P.gate u) := by
    have hu : u.1.val%3 = 2 := by rw [hk,ht]
    rw [P.gate_final hu,← hb]
    exact (P.atThread u hu).lane.scheduled (P.atThread u hu).walk (regular hu) cap
  have eq := Meet.observed P.gate _ _ _ h down plans (by
    intro u hk hb hw
    have hu : u.1.val%3 = 2 := by rw [hk,ht]
    unfold Meet.Bad
    rw [P.gate_final hu]
    exact ok u hu (Fin.ext hk) hb hw) _ t rfl rfl rfl rfl
  rw [P.gate_final ht] at eq
  exact eq hc seen short

end Fine.Plans
end Lachesis.SpeculativeTree
#print axioms Lachesis.SpeculativeTree.Fine.Plans.observed
