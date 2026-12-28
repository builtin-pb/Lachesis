import Kernels.SpeculativeTree.Stall

/-! # The first incomplete launch cannot be held back by a later one

Every earlier launch of this stream is named, either by the implicit
stream dependency or by the same call's in-flight list. -/

namespace Lachesis.SpeculativeTree
open Front Exec

namespace Stall
variable {S : Launches} {n : Nat} {calls : Nat → Batch} (σ : Stall S n calls) {t u : S.Thread} {e b : σ.E}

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
  show σ.X.launchOf u ∈ S.host.prereqs (σ.X.launchOf t) ∨
    σ.X.launchOf u ∈ S.host.inFlight (σ.X.launchOf t) ↔ _
  rw [σ.launch,σ.launch]
  change u.1.val ∈ (S.launches[t.1.val]?).elim [] (·.prereqs) ∨
    u.1.val ∈ (S.launches[t.1.val]?).elim [] (·.inFlight) ↔ _
  rw [List.getElem?_eq_getElem t.1.isLt,Option.elim_some,Option.elim_some,
    σ.hc.before t.1.isLt,σ.hc.flight t.1.isLt]
  omega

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

private theorem free {k} (prev : ∀ v : S.Thread, v.1.val < k → σ.Finished v)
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

theorem round (term : σ.Terminal) : ∃ k, k < 3 * n ∧ σ.Round k := by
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
    have len := σ.hc.1
    change t.1.val = k at eq
    omega
  · rintro v h b ⟨hw,hv⟩
    have hr := ((σ.hang.2.1.2 b (blocks_thread hw.2.1)).mp hw.1).resolve_right (σ.free prev h hv)
    exact σ.blocked b hw hr.1

end Stall

end Lachesis.SpeculativeTree
#print axioms Lachesis.SpeculativeTree.Stall.round
