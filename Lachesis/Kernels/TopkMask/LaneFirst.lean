import Kernels.TopkMask.LaneEnded

/-! # The first unfinished launch

A held cluster requires the entire preceding launch to have ended.
Those exits are done events, so their clusters are held, and the
argument descends to every earlier launch. Consequently no cluster
from a later launch can keep the first unfinished launch back.
-/

namespace Lachesis.TopkMask.Lane
open Front Exec
variable {S : Launches} {E : Type} {D : E → Prop} {R : Nat × Nat → Prop}
    {X : Exec (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host) E}
    {t u : S.Thread} {e b : E}

private theorem same (ht : X.thOf e = some t) (h : b = e ∨ X.po b e) : X.thOf b = some t := by
  rcases h with rfl|⟨_,_,_,_,_,_,_,a,c,_⟩
  · exact ht
  · simpa [thOf,a,c] using ht

variable (H : History S) (hi : S.prog.Runs H.runs) (hx : S.prog.Executes H.runs X)
    (hang : X.HangAt D R)

include hx in
private theorem thread (ht : X.thOf e = some t) : X.IsThread e := by
  obtain ⟨_,_,_,hn,_⟩ := hx.upTo
  cases he : X.ev e with
  | init => simp [thOf,he] at ht
  | own => exact ⟨_,_,_,_,he⟩
  | unit =>
    obtain ⟨u,i,d,j,r,x,_,hr,hm,_⟩ := Prog.unit_name hn he
    rw [H.noUnits u i r hr] at hm
    simp at hm

include hx in
private theorem launch (v : S.Thread) : X.launchOf v = v.1.val := by
  obtain ⟨_,_,_,_,_,hc,hl,_⟩ := hx.upTo
  rw [launchOf,hc,hl]
  rfl

include hi hx hang in
private theorem unfinished : ∃ t, ¬X.Ended D t := by
  by_contra! all
  obtain ⟨e,he,nd⟩ := hang.2.2.2.1
  rcases (hang.2.1.2 e he).mp nd with ⟨_,b,hw,_⟩|⟨_,_,back⟩
  · obtain ⟨t,_,_,_,hb⟩ := blocks_thread hw.2.1
    exact pending H hi hx hang hw (by simp [thOf,hb]) (all t)
  · rcases back with ⟨_,_,u,_,hu,_⟩|⟨_,⟨u,_,hu⟩|⟨u,_,hu,_⟩⟩ <;> exact hu (all u)

include hi hx hang in
private theorem held_before (later : t.1.val < u.1.val)
    (held : R (X.clu (X.cta u))) : X.Ended D t := by
  suffices f : ∀ n, ∀ v : S.Thread, v.1.val = n → t.1.val < n →
      R (X.clu (X.cta v)) → X.Ended D t from f _ u rfl later held
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro v hv lt hr
    have prev (q : S.Thread) (hq : q.1.val + 1 = n) : X.Ended D q := by
      refine (hang.2.1.1.2 q v hr).1 ?_
      show X.launchOf q ∈ S.host.prereqs (X.launchOf v)
      rw [launch H hx,launch H hx]
      change q.1.val ∈ (S.launches[v.1.val]?).elim [] (·.prereqs)
      obtain ⟨_,c⟩ := H.call v.1
      rw [List.getElem?_eq_getElem v.1.isLt,Option.elim_some]
      change q.1.val ∈ S.launches[v.1].prereqs
      rw [c.stream.2.2,ite_eq_right (by omega)]
      exact List.mem_singleton.mpr (by omega)
    by_cases near : t.1.val + 1 = n
    · exact prev t near
    obtain ⟨q,hq⟩ := H.threadExists ⟨n-1,by have := v.1.isLt; omega⟩
    have hqn : q.1.val = n-1 := congrArg Fin.val hq
    obtain ⟨e,de,_,_,he⟩ := exit_of_ended H hi hx (prev q (by omega))
    have held' := hang.2.1.1.1 e ⟨_,_,_,_,he⟩ de
    refine ih (n-1) (by omega) q hqn (by omega) ?_
    simpa [cluOf,ctaOf,thOf,he] using held'

include hx in
private theorem prior {κ : Fin S.launches.length} (hk : t.1 = κ)
    (prev : ∀ v : S.Thread, v.1.val < κ.val → X.Ended D v)
    (dep : X.Prereq u t ∨ X.InFlight u t) : X.Ended D u := by
  have lt := H.accepts.earlier (X.launchOf t) (X.launchOf u) (List.mem_append.mpr dep)
  rw [launch H hx,launch H hx,hk] at lt
  exact prev u lt

include hx in
private theorem free {κ : Fin S.launches.length}
    (prev : ∀ v : S.Thread, v.1.val < κ.val → X.Ended D v)
    (post : ∀ v : S.Thread, κ.val < v.1.val → ¬R (X.clu (X.cta v)))
    (hk : t.1 = κ) (ht : X.thOf e = some t) : ¬X.KeptBack D R e := by
  rintro ⟨t',ht',back⟩
  have eq : t' = t := Option.some.inj (ht'.symm.trans ht)
  subst t'
  rcases back with ⟨_,w,u,⟨v,hv,hw⟩,hu,hwe⟩|⟨_,⟨u,dep,hu⟩|⟨u,held,hu,ne,_⟩⟩
  · have eq : v = t := Option.some.inj (hv.symm.trans (same ht hwe))
    subst v
    exact hu (prior H hx hk prev (hw.imp And.right And.right))
  · exact hu (prior H hx hk prev dep)
  · rw [launch H hx,launch H hx,hk] at ne
    exact (Nat.lt_or_gt_of_ne ne).elim (fun lt => hu (prev u lt)) (fun lt => post u lt held)

include hi hx hang in
theorem first_launch
    (full : ∀ t, (∀ e, X.thOf e = some t → D e) → X.Ended D t) :
    ∃ κ : Fin S.launches.length,
      (∀ t : S.Thread, t.1.val < κ.val → X.Ended D t) ∧
      (∀ t : S.Thread, κ.val < t.1.val → ∀ e, X.thOf e = some t → ¬D e) ∧
      (∀ t : S.Thread, t.1 = κ →
        X.Ended D t ∨ ∃ b, X.WaitsAt D b ∧ X.thOf b = some t) ∧
      (∃ b, ∃ t : S.Thread, t.1 = κ ∧ X.WaitsAt D b ∧ X.thOf b = some t) ∧
      (∀ b, ∀ t : S.Thread, t.1 = κ → X.WaitsAt D b → X.thOf b = some t → R (X.cluOf b)) := by
  classical
  have open_ : ∃ n, ∃ t : S.Thread, t.1.val = n ∧ ¬X.Ended D t := by
    obtain ⟨t,ht⟩ := unfinished H hi hx hang
    exact ⟨_,t,rfl,ht⟩
  obtain ⟨v,hv,nv⟩ := Nat.find_spec open_
  have prev (u : S.Thread) (lt : u.1.val < v.1.val) : X.Ended D u := by
    by_contra hn
    rw [hv] at lt
    exact (Nat.not_le.mpr lt) (Nat.find_min' open_ ⟨u,rfl,hn⟩)
  have post (u : S.Thread) (gt : v.1.val < u.1.val) : ¬R (X.clu (X.cta u)) :=
    fun hr => nv (held_before H hi hx hang gt hr)
  have waiting (u : S.Thread) (hk : u.1 = v.1) (nu : ¬X.Ended D u) :
      ∃ b, X.WaitsAt D b ∧ X.thOf b = some u := by
    have no := mt (full u) nu
    push Not at no
    obtain ⟨e,ht,nd⟩ := no
    obtain ⟨_,b,hw,hbe⟩ := ((hang.2.1.2 e (thread H hx ht)).mp nd).resolve_right
      (free H hx prev post hk ht)
    exact ⟨b,hw,same ht hbe⟩
  refine ⟨v.1,prev,?_,fun t hk => or_iff_not_imp_left.mpr (waiting t hk),?_,?_⟩
  · intro u gt e ht de
    have he := thread H hx ht
    have hr := hang.2.1.1.1 e he de
    obtain ⟨q,_,_,_,hq⟩ := he
    have eq : q = u := by simpa [thOf,hq] using ht
    subst q
    exact post u gt (by simpa [cluOf,ctaOf,thOf,hq] using hr)
  · obtain ⟨b,hw,hv⟩ := waiting v rfl nv
    exact ⟨b,v,rfl,hw,hv⟩
  · intro b t hk hw ht
    exact (((hang.2.1.2 b (blocks_thread hw.2.1)).mp hw.1).resolve_right
      (free H hx prev post hk ht)).1

end Lachesis.TopkMask.Lane
#print axioms Lachesis.TopkMask.Lane.first_launch
