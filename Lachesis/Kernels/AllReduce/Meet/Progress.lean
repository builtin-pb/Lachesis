import Kernels.AllReduce.Meet.Pending

/-! # All twelve meetings make progress

If the threads have passed every smaller ordinal, a pending operation can be no earlier than the meeting in question. First advance its warp stage, then its CTA stage if it has one. -/

namespace Lachesis.AllReduce.Stall
open Front Exec

variable {S : Launches} {C : Calls} (σ : Stall S C)
    (P : ∀ t, σ.H.Prefix t) (K : History.PushPlans P) (N : History.NormPlans P)
    {t : S.Thread} {e : σ.E} {i j k m n : Nat} {x : Ev Location}

include K N

private theorem reach (round : σ.Round (2*j+1)) (hm : m < 12)
    (prev : ∀ l < m, σ.Passed P N j l) : σ.Reached P N j m := by
  intro u hu owner b p k x wait ev
  rcases lt_or_ge p (Norm.gridAt u.2.2.val (N u hu).saveAt) with before|after
  · obtain ⟨l,_,pos,h⟩ := σ.pending P K N round hu owner wait ev before
    rcases lt_trichotomy l m with lt|rfl|gt
    · exact absurd pos (prev l lt u hu owner _ _ _ _ wait ev).ne'
    · exact .inr ⟨pos.symm,by rcases h with ⟨rfl,_⟩|⟨rfl,_⟩ <;> decide⟩
    · exact .inl (((N u hu).pos_lt gt).trans_eq pos.symm)
  · exact .inl (((N u hu).before hm).trans_le after)

private theorem pass_warp (round : σ.Round (2*j+1)) (hm : m < 12) (ready : σ.Reached P N j m)
    (ht : 8 ≤ t.1.val%16) (hk : t.1.val/8 = 2*j+1)
    (wait : σ.X.WaitsAt σ.D e) (ev : σ.X.ev e = .own t (t,i) k x) :
    (N t ht).pos m < i ∨ (N t ht).pos m = i ∧ k=3 ∧ (m=0 ∨ m=6) := by
  rcases ready t ht hk _ _ _ _ wait ev with lt|⟨rfl,_⟩
  · exact .inl lt
  obtain ⟨l,_,pos,h⟩ := σ.pending P K N round ht hk wait ev ((N t ht).before hm)
  obtain rfl : m = l := by
    rcases lt_trichotomy m l with lt|eq|gt
    · exact absurd pos ((N t ht).pos_lt lt).ne
    · exact eq
    · exact absurd pos ((N t ht).pos_lt gt).ne'
  rcases h with ⟨rfl,v,rfl⟩|h
  · exact (σ.no_meet P K N round hm ready ht hk wait ev).elim
  · exact .inr ⟨rfl,h⟩

theorem passed (round : σ.Round (2*j+1)) (hm : m < 12) : σ.Passed P N j m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have ready := σ.reach P K N round hm (fun l hl => ih l hl (hl.trans hm))
    intro t ht hk e i k x wait ev
    rcases σ.pass_warp P K N round hm ready ht hk wait ev with lt|⟨_,_,bar⟩
    · exact lt
    obtain ⟨d,hd⟩ : ∃ d : CtaBar, m = d.meeting := by
      rcases bar with rfl|rfl
      · exact ⟨.count,rfl⟩
      · exact ⟨.sums,rfl⟩
    have pos (u : S.Thread) (hu : 8 ≤ u.1.val%16) : (N u hu).pos m = d.pos N u hu := by
      cases d <;> rw [hd] <;> rfl
    rw [pos]
    refine σ.past_bar P K N d round ht hk ?_ wait ev
    intro u hu same _ b p f y w hy
    rw [← pos]
    have eq : u.1.val / 8 = 2*j+1 := by rwa [same]
    rcases σ.pass_warp P K N round hm ready hu eq w hy with lt|⟨at_,rfl,_⟩
    · exact .inl lt
    · exact .inr ⟨at_,by decide⟩

theorem no_norm (row : C.rows[j]? = some n) (round : σ.Round (2*j+1)) : False := by
  obtain ⟨t,hk,b,wait,th⟩ := round.pending
  have ht : 8 ≤ t.1.val%16 := by omega
  obtain ⟨u,q,k,x,ev⟩ := blocks_thread wait.2.1
  obtain rfl : t = u := by simpa [thOf,ev] using th.symm
  obtain ⟨_,_,_,valid,_⟩ := σ.hx.upTo
  obtain ⟨i,_,rfl,_⟩ := Prog.own_name valid ev
  rcases lt_or_ge i (Norm.gridAt t.2.2.val (N t ht).saveAt) with before|after
  · obtain ⟨m,hm,pos,_⟩ := σ.pending P K N round ht hk wait ev before
    exact absurd pos (σ.passed P K N round hm t ht hk _ _ _ _ wait ev).ne'
  let aligned := fun u => σ.aligned (P u)
  let ord : σ.H.BlockOrdered := History.bar_ordered P aligned K N
  let A := History.Control.of_plans P aligned K N ord
  have grid : A.grid t ≤ i := by rw [History.Control.of_plans_grid P aligned K N ord ht]; exact after
  have idx : t.1.val = norm j (t.1.val%8) := by unfold norm; omega
  refine σ.no_count A (Nat.mod_lt t.1.val (by decide)) row round ?_ idx wait ev grid
  intro v hv lane e p a y w hy
  have same := hv.trans idx.symm
  have hn : 8 ≤ v.1.val%16 := by rwa [same]
  refine σ.past_increment P N hn lane w hy ?_
  exact σ.passed P K N round (m:=0) (by decide) v hn (by rwa [same]) _ _ _ _ w hy

#print axioms no_norm

end Lachesis.AllReduce.Stall
