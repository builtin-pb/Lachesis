import Kernels.FA4SplitContext.Stall
import Kernels.MegaMoeEightGpus.OrderCause

/-! # A held cluster cannot strand its producer -/

namespace Lachesis.FA4SplitContext
open Front Exec

namespace Stall
variable {gate : Call} {S : Launches} {A B C : Launched} (σ : Stall gate S A B C) {t u : S.Thread} {e b : σ.E}

private theorem same (ht : σ.X.thOf e = some t) (h : b = e ∨ σ.X.po b e) :
    σ.X.thOf b = some t := by
  rcases h with rfl|⟨_,_,_,_,_,_,_,a,c,_⟩
  · exact ht
  · simpa [thOf,a,c] using ht

private theorem launch (v : S.Thread) : σ.X.launchOf v = v.1.val := by
  obtain ⟨_,_,_,_,_,hc,hl,_⟩ := σ.hx.upTo
  rw [launchOf,hc,hl]
  rfl

private theorem order (u t : S.Thread) :
    σ.X.Prereq u t ∨ σ.X.InFlight u t ↔ u.1.val < t.1.val := by
  have h := u.1.isLt
  have k := t.1.isLt
  have len : S.launches.length = 3 := by rw [σ.hl]; rfl
  obtain ⟨p,q,r⟩ := σ.hc.stream
  have i := (σ.hc.device A (by simp)).1
  have j := (σ.hc.device B (by simp)).1
  have l := (σ.hc.device C (by simp)).1
  rw [Prereq,InFlight,σ.launch,σ.launch]
  change u.1.val ∈ S.host.prereqs t.1.val ∨ u.1.val ∈ S.host.inFlight t.1.val ↔ _
  rcases (show t.1.val = 0 ∨ t.1.val = 1 ∨ t.1.val = 2 by omega) with e|e|e <;>
    simp [Launches.host,e,σ.hl,p,i,q,j,r,l] <;> omega

private theorem finished_held (h : σ.Finished t) : σ.R (σ.X.clu (σ.X.cta t)) := by
  obtain ⟨q,k,e,he⟩ := h
  have ev := σ.hp.own_iff.mp he
  simpa [cluOf,ctaOf_own ev] using σ.hang.2.1.1.1 e.val ⟨_,_,_,_,ev⟩ e.property

private theorem held_before (before : t.1.val < u.1.val)
    (held : σ.R (σ.X.clu (σ.X.cta u))) : σ.R (σ.X.clu (σ.X.cta t)) := by
  obtain ⟨pre,early⟩ := σ.hang.2.1.1.2 t u held
  rcases (σ.order t u).mpr before with h|h
  · exact σ.finished_held (σ.exit (pre h))
  rcases early h with ⟨g,dg,⟨_,_,_,hg⟩,eq⟩|⟨ended,_⟩
  · simpa [cluOf,eq] using σ.hang.2.1.1.1 g ⟨_,_,_,_,hg⟩ dg
  · exact σ.finished_held (σ.exit ended)

theorem free {k} (prev : ∀ v : S.Thread, v.1.val < k → σ.Finished v)
    (eq : t.1.val = k) (ht : σ.X.thOf e = some t) : ¬σ.X.KeptBack σ.D σ.R e := by
  have prior (v : S.Thread) (dep : σ.X.Prereq v t ∨ σ.X.InFlight v t) : σ.X.Ended σ.D v := by
    have := (σ.order v t).mp dep
    exact σ.ended (prev v (by omega))
  rintro ⟨t',ht',back⟩
  have : t' = t := Option.some.inj (ht'.symm.trans ht)
  subst t'
  rcases back with ⟨_,w,u,⟨v,hv,hw⟩,hu,hwe⟩|⟨miss,⟨u,dep,hu⟩|⟨u,held,hu,ne,dev⟩⟩
  · obtain rfl : v = t := Option.some.inj (hv.symm.trans (σ.same ht hwe))
    exact hu (prior u (hw.imp And.right And.right))
  · exact hu (prior u dep)
  · rw [σ.launch,σ.launch] at ne
    rcases Nat.lt_or_gt_of_ne ne with lt|lt
    · exact hu (σ.ended (prev u (by omega)))
    · exact miss (σ.held_before lt held)

private theorem unfinished {k} (prev : ∀ v : S.Thread, v.1.val < k → σ.Finished v)
    (eq : t.1.val = k) (miss : ¬σ.Done t) :
    σ.R (σ.X.clu (σ.X.cta t)) ∧ ∃ b, σ.Waiting t b := by
  obtain ⟨e,he,ht,nd⟩ := σ.undone miss
  obtain ⟨held,b,hw,hb⟩ := ((σ.hang.2.1.2 e he).mp nd).resolve_right (σ.free prev eq ht)
  obtain ⟨_,_,_,_,ev⟩ := he
  exact ⟨by simpa [cluOf,ctaOf,ht,ev] using held,b,hw,σ.same ht hb⟩

theorem round (term : σ.Terminal) : ∃ k, k < 3 ∧ σ.Round k := by
  classical
  have miss : ∃ k, ∃ t : S.Thread, t.1.val = k ∧ ¬σ.Done t := by
    obtain ⟨e,⟨t,_,_,_,he⟩,nd⟩ := σ.hang.2.2.2.1
    exact ⟨_,t,rfl,fun d => nd (d _ (by simp [thOf,he]))⟩
  let k := Nat.find miss
  obtain ⟨t,eq,nd⟩ := Nat.find_spec miss
  have done (v : S.Thread) (lt : v.1.val < k) : σ.Done v := by
    by_contra ne
    exact (Nat.not_le.mpr lt) (Nat.find_min' miss ⟨v,rfl,ne⟩)
  have prev (v) (lt) := σ.finished term (done v lt)
  have both (u : S.Thread) (h : u.1.val = k) :
      σ.R (σ.X.clu (σ.X.cta u)) ∧ (σ.Finished u ∨ ∃ b, σ.Waiting u b) := by
    by_cases d : σ.Done u
    · have exit := σ.finished term d
      exact ⟨σ.finished_held exit,.inl exit⟩
    exact (σ.unfinished prev h d).imp_right Or.inr
  refine ⟨k,?_,prev,done,fun v h => (both v h).1,fun v h => (both v h).2,?_,
    t,eq,(σ.unfinished prev eq nd).2⟩
  · have := t.1.isLt
    have len : S.launches.length = 3 := by rw [σ.hl]; rfl
    change t.1.val = k at eq
    omega
  · rintro v h b ⟨hw,hv⟩
    have hr := ((σ.hang.2.1.2 b (blocks_thread hw.2.1)).mp hw.1).resolve_right (σ.free prev h hv)
    exact σ.blocked b hw hr.1

end Stall

end Lachesis.FA4SplitContext
#print axioms Lachesis.FA4SplitContext.Stall.round
