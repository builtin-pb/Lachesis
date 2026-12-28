import Kernels.FA4Backward.Main.AllocProtectSites
import Kernels.FA4Backward.Main.Cluster

/-! # The hand-over byte belongs to the even CTA

Every access is a cluster-scope operation on a single shared byte.
The remote nonzero test follows the even CTA's own grant, and
the remote reset follows that test. To finish the lifetime proof
we only need the path from a later ordinary operation of the odd
lane to an even exit, supplied by the final peer handshake at 296.
-/

namespace Lachesis.Backward.Main.Alloc
open Front Setup Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {S : Launches} {H : History S} {c : Nat} {a b : H.E}

def HandEvents (H : History S) (c : Nat) : Prop :=
  ∀ a, ¬H.X.IsInit a → H.X.In a (hand c) →
    ∃ t : S.Thread, ∃ i k y, t.1.val = 1 ∧ H.X.ev a = .own t (t,i) k y ∧ Handle.Grant H t i

namespace HandEvents

private theorem facts (ev : HandEvents H c) (D : Setup S)
    (na : ¬H.X.IsInit a) (la : H.X.In a (hand c)) :
    ∃ t : S.Thread, ∃ i k, ∃ op : Op Empty .thread,
      H.X.ev a = .own t (t,i) k (.acc ⟨[hand c],op⟩) ∧
      H.X.cluOf a = (1,c-c%2) ∧ op.scope? = some .cluster ∧ op.defined := by
  obtain ⟨t,i,k,y,ht,he,g⟩ := ev _ na la
  obtain ⟨_,eq,op⟩ := hand_event g he la
  have same : c-c%2 = block t-block t%2 := Loc.hand.inj (Prod.mk.inj eq).2
  have clu : H.X.cluOf a = (1,c-c%2) := by
    rw [Cluster.home (D:=D) ⟨ht⟩ he,ht,same]
  rw [eq]
  rcases op with ⟨cmd,v,rfl,_⟩ | ⟨n,rfl,_⟩
  · have ans : (Cond.cmp cmd 8 false 0 false).eval v = some true :=
      beq_iff_eq.mp (show ((Cond.cmp cmd 8 false 0 false).eval v == some true) = true
        from H.ok.blocks_answers he rfl)
    exact ⟨_,_,_,_,he,clu,rfl,by simp [Op.defined,ans]⟩
  exact ⟨_,_,_,_,he,clu,rfl,rfl⟩

theorem strong (ev : HandEvents H c) (D : Setup S)
    (na : ¬H.X.IsInit a) (nb : ¬H.X.IsInit b)
    (la : H.X.In a (hand c)) (lb : H.X.In b (hand c)) : H.X.MorallyStrong a b := by
  obtain ⟨_,_,_,_,ha,ca,sa,_⟩ := ev.facts D na la
  obtain ⟨_,_,_,_,hb,cb,sb,_⟩ := ev.facts D nb lb
  refine MorallyStrong.of_acc ha hb (.inr ⟨?_,?_⟩) ?_ ?_
  · simp [ScopeIncludes,scope?,acc?,ha,sa,ca,cb]
  · simp [ScopeIncludes,scope?,acc?,hb,sb,ca,cb]
  · rintro _ rfl; cases sa
  rintro _ rfl; cases sb

def ThroughExit (H : History S) (c : Nat) :=
  ∀ ⦃t : S.Thread⦄ ⦃i⦄, t.1.val = 1 → lane t = 0 → block t = c-c%2+1 →
    Handle.Grant H t i → H.Present t i →
    ∃ j k y a e, i < j ∧ H.X.ev a = .own t (t,j) k y ∧ H.X.tcgen05 a = false ∧
      H.X.BasePath a e ∧ H.X.IsExit e ∧ H.X.ctaOf e = (1,c-c%2)

theorem lifetime (ev : HandEvents H c) (D : Setup S) (g : Handle.Census H)
    (alloc : Events H c) (tail : ThroughExit H c) (remote : H.X.Remote a (hand c)) :
    H.X.InLifetime (H.X.home (hand c)) a := by
  have ni := remote.not_init
  obtain ⟨_,hl,_,away⟩ := remote
  obtain ⟨t,i,k,y,ht,he,grant⟩ := ev a ni hl
  obtain ⟨lead,eq,use⟩ := hand_event grant he hl
  obtain ⟨_,_,_,_,_,ct,_,_,hm,_⟩ := H.graph
  have home : H.X.home (hand c) = (1,c-c%2) := by rw [hm]; rfl
  have diff : block t ≠ c-c%2 := by
    intro h
    apply away
    have here : H.X.originCta a = H.X.ctaOf a := by simp [originCta,he]
    rw [here,ctaOf_own he,home,ct]
    exact Prod.ext ht h
  have cluster : c-c%2 = block t-block t%2 := Loc.hand.inj (Prod.mk.inj eq).2
  have odd : block t%2 = 1 := by omega
  obtain ⟨j,n,v,b,e,lt,hb,tc,path,ex,loc⟩ := tail ht lead (by omega) grant ⟨_,_,_,he⟩
  rw [home]
  refine ⟨?_,e,ex,loc,.inl ?_⟩
  · suffices born : ∃ z, Changed H c z .take ∧ H.X.Before z a by
      obtain ⟨z,hz,bef⟩ := born
      exact ⟨z,(alloc.home hz).1,(alloc.home hz).2,.inr bef⟩
    rcases use with ⟨cmp,_,rfl,ne⟩|⟨_,rfl,prior,_⟩
    · rw [ne odd,← eq] at he
      exact delivered g D he
    obtain ⟨m,r,hr,h,ok⟩ := grant
    obtain ⟨w,stage,_⟩ := odd_stores lead odd h ok
    obtain ⟨z,hz⟩ := H.earlier he (j:=0)
      (z:=.acc ⟨[hand (block t)],.read (.strong .relaxed .cluster)
        (.wait (.cmp .ne 8 false 0 false)) w⟩) (.inr ⟨rfl,prior⟩) (by rw [ownAt,hr]; simp [stage])
    rw [← eq] at hz
    obtain ⟨p,hp,before⟩ := delivered g D hz
    have after : H.X.Before z a :=
      .single (.inl (.inl ⟨.inl (by simp [blocks,acc?,hz,Op.blocks]),
        H.po hz he (.inr ⟨rfl,prior⟩),.inr ⟨.inl (by simp [Writes,acc?,he,Op.writes]),
          .inr (.inr (.inl (by simp [Exec.strong,scope?,acc?,he,Op.scope?])))⟩⟩))
    exact ⟨p,hp,before.trans after⟩
  rcases use with ⟨_,_,rfl,_⟩|⟨_,rfl,_⟩ <;>
    exact path.po_acc (H.po he hb (.inl lt)) he tc

theorem protect (ev : HandEvents H c) (D : Setup S) (g : Handle.Census H)
    (alloc : Events H c) {done : Prop} (tail : done → ThroughExit H c) :
    H.X.Protected (hand c) done := by
  refine ⟨fun _ _ _ na nb la lb _ => .inl (ev.strong D na nb la lb).atomic,?_,?_,?_,?_,
    fun hd _ remote => ev.lifetime D g alloc (tail hd) remote,?_⟩
  · intro _ w _ _ _ _ hw hl
    obtain ⟨n,_,wv,_⟩ := g.message D hw hl
    exact .inl ⟨n,wv⟩
  · intro _ a ni _ hl op hop
    obtain ⟨_,_,_,_,he,_,_,defn⟩ := ev.facts D ni hl
    simp [acc?,he] at hop
    subst op
    simpa only [Op.defined_mapR] using defn
  · intro a _ co _ obj _ _ hl _
    obtain ⟨_,_,wv,_⟩ := g.message D (H.ok.wf.co_wf _ _ co).1 hl
    rw [wv] at obj
    cases obj
  · intro _ _ _ _ _ _
    rw [H.graph.space]
    simp [Launches.prog,D.ls,hand,Vars.spaceOf]
  intro _ _ _ hw _ hl _
  obtain ⟨_,_,wv,_⟩ := g.message D hw hl
  rw [wv]
  rfl

end HandEvents
end Lachesis.Backward.Main.Alloc

#print axioms Lachesis.Backward.Main.Alloc.HandEvents.protect
