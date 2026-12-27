import Kernels.MoeDispatch.Launch.Stall

/-! # The first unfinished set of eight launches

All its preceding launches have ended. A later one held on the same device cannot be holding it back. Each of its CTAs must have issued a trigger or ended before the later one started, so that CTA itself is held. This works even when preparatory and consuming launches overlap and some other rank is ahead. -/

namespace Lachesis.Dispatch
open Front Exec

namespace Stall
variable {S : Launches} {C : Calls} (σ : Stall S C) {t u : S.Thread} {e b : σ.E}

private theorem same (ht : σ.X.thOf e = some t) (h : b = e ∨ σ.X.po b e) :
    σ.X.thOf b = some t := by
  rcases h with rfl|⟨_,_,_,_,_,_,_,a,c,_⟩
  · exact ht
  · simpa [thOf,a,c] using ht

private theorem launch (v : S.Thread) : σ.X.launchOf v = v.1.val := by
  obtain ⟨_,_,_,_,_,hc,hl,_⟩ := σ.hx.upTo
  rw [launchOf,hc,hl]
  rfl

private theorem device (v : S.Thread) : S.host.device (σ.X.launchOf v) = v.1.val % 8 := by
  rw [σ.launch]
  change (S.launches[v.1.val]?).elim 0 (·.device) = _
  rw [List.getElem?_eq_getElem v.1.isLt]
  change S.launches[v.1].device = _
  rw [σ.hc.call]
  rfl

private theorem order (u t : S.Thread) :
    σ.X.Prereq u t ∨ σ.X.InFlight u t ↔ u.1.val < t.1.val ∧ u.1.val % 8 = t.1.val % 8 ∧
      t.1.val/48 ≤ u.1.val/48 + 1 := by
  show σ.X.launchOf u ∈ S.host.prereqs (σ.X.launchOf t) ∨
    σ.X.launchOf u ∈ S.host.inFlight (σ.X.launchOf t) ↔ _
  rw [σ.launch,σ.launch]
  simpa [Launches.host] using σ.hc.order t.1 u.1.val

private theorem finished_held (h : σ.Finished t) : σ.R (σ.X.clu (σ.X.cta t)) := by
  obtain ⟨q,k,e,he⟩ := h
  have ev := σ.hp.own_iff.mp he
  simpa [cluOf,ctaOf_own ev] using σ.hang.2.1.1.1 e.val ⟨_,_,_,_,ev⟩ e.property

private theorem held_near (near : u.1.val/48 ≤ t.1.val/48 + 1) (before : t.1.val < u.1.val) (rank : t.1.val % 8 = u.1.val % 8)
    (held : σ.R (σ.X.clu (σ.X.cta u))) : σ.R (σ.X.clu (σ.X.cta t)) := by
  obtain ⟨pre,early⟩ := σ.hang.2.1.1.2 t u held
  rcases (σ.order t u).mpr ⟨before,rank,near⟩ with h|h
  · exact σ.finished_held (σ.exit (pre h))
  rcases early h with ⟨g,dg,⟨_,_,_,hg⟩,eq⟩|⟨ended,_⟩
  · simpa [cluOf,eq] using σ.hang.2.1.1.1 g ⟨_,_,_,_,hg⟩ dg
  · exact σ.finished_held (σ.exit ended)

/-- If the later launch is more than one call ahead, its previous prepare is
also held. Repeat until a launch that directly names the earlier grid. -/
private theorem held_before (before : t.1.val < u.1.val) (rank : t.1.val % 8 = u.1.val % 8)
    (held : σ.R (σ.X.clu (σ.X.cta u))) : σ.R (σ.X.clu (σ.X.cta t)) := by
  induction n : u.1.val using Nat.strong_induction_on generalizing u with
  | ind i ih =>
    by_cases near : u.1.val/48 ≤ t.1.val/48+1
    · exact σ.held_near near before rank held
    let κ : Fin S.launches.length :=
      ⟨48 * (u.1.val/48-1) + u.1.val%8, by have := u.1.isLt; omega⟩
    have launchable := (σ.H.admits κ).launchable
    let v : S.Thread := ⟨κ, ⟨0,launchable.1⟩, ⟨0,launchable.2.1⟩⟩
    have num : v.1.val = 48 * (u.1.val/48-1) + u.1.val%8 := rfl
    have mid := σ.held_near (t := v) (by omega) (by omega) (by omega) held
    exact ih v.1.val (by omega) (u := v) (by omega) (by omega) mid rfl

private theorem free {k} (prev : ∀ v : S.Thread, v.1.val / 8 < k → σ.Finished v)
    (eq : t.1.val / 8 = k) (ht : σ.X.thOf e = some t) : ¬σ.X.KeptBack σ.D σ.R e := by
  have prior (v : S.Thread) (dep : σ.X.Prereq v t ∨ σ.X.InFlight v t) : σ.X.Ended σ.D v := by
    obtain ⟨_,_,_⟩ := (σ.order v t).mp dep
    exact σ.ended (prev v (by omega))
  rintro ⟨t',ht',back⟩
  have : t' = t := Option.some.inj (ht'.symm.trans ht)
  subst t'
  rcases back with ⟨_,w,u,⟨v,hv,hw⟩,hu,hwe⟩|⟨miss,⟨u,dep,hu⟩|⟨u,held,hu,ne,dev⟩⟩
  · obtain rfl : v = t := Option.some.inj (hv.symm.trans (σ.same ht hwe))
    exact hu (prior u (hw.imp And.right And.right))
  · exact hu (prior u dep)
  · rw [σ.launch,σ.launch] at ne
    change S.host.device _ = S.host.device _ at dev
    rw [σ.device,σ.device] at dev
    rcases Nat.lt_or_gt_of_ne ne with lt|lt
    · exact hu (σ.ended (prev u (by omega)))
    · exact miss (σ.held_before lt dev.symm held)

private theorem unfinished {k} (prev : ∀ v : S.Thread, v.1.val / 8 < k → σ.Finished v)
    (eq : t.1.val / 8 = k) (miss : ¬σ.Done t) :
    σ.R (σ.X.clu (σ.X.cta t)) ∧ ∃ b, σ.Waiting t b := by
  obtain ⟨e,he,ht,nd⟩ := σ.undone miss
  obtain ⟨held,b,hw,hb⟩ := ((σ.hang.2.1.2 e he).mp nd).resolve_right (σ.free prev eq ht)
  obtain ⟨_,_,_,_,ev⟩ := he
  exact ⟨by simpa [cluOf,ctaOf,ht,ev] using held,b,hw,σ.same ht hb⟩

theorem round (term : σ.Terminal) : ∃ k, k < 6 * C.count ∧ σ.Round k := by
  classical
  have miss : ∃ k, ∃ t : S.Thread, t.1.val / 8 = k ∧ ¬σ.Done t := by
    obtain ⟨e,⟨t,_,_,_,he⟩,nd⟩ := σ.hang.2.2.2.1
    exact ⟨_,t,rfl,fun d => nd (d _ (by simp [thOf,he]))⟩
  let k := Nat.find miss
  obtain ⟨t,eq,nd⟩ := Nat.find_spec miss
  have done (v : S.Thread) (lt : v.1.val / 8 < k) : σ.Done v := by
    by_contra ne
    exact (Nat.not_le.mpr lt) (Nat.find_min' miss ⟨v,rfl,ne⟩)
  have prev (v) (lt) := σ.finished term (done v lt)
  have both (u : S.Thread) (h : u.1.val / 8 = k) :
      σ.R (σ.X.clu (σ.X.cta u)) ∧ (σ.Finished u ∨ ∃ b, σ.Waiting u b) := by
    by_cases d : σ.Done u
    · have exit := σ.finished term d
      exact ⟨σ.finished_held exit,.inl exit⟩
    exact (σ.unfinished prev h d).imp_right Or.inr
  refine ⟨k,?_,prev,done,fun v h => (both v h).1,fun v h => (both v h).2,?_,
    t,eq,(σ.unfinished prev eq nd).2⟩
  · have := t.1.isLt
    have len := σ.hc.length
    change t.1.val / 8 = k at eq
    omega
  · rintro v h b ⟨hw,hv⟩
    have hr := ((σ.hang.2.1.2 b (blocks_thread hw.2.1)).mp hw.1).resolve_right (σ.free prev h hv)
    exact σ.blocked b hw hr.1

end Stall

end Lachesis.Dispatch
#print axioms Lachesis.Dispatch.Stall.round
