import Kernels.AllReduce.Bar.Answer

/-! # Reaching the two CTA waits in a stalled round

Once each peer has reached its arrival, a supposed wait on that very step can only be in stage three. Stage two is done and contributes to the phase. This works also at barrier one where 27 warps skip the CTA wait. -/

namespace Lachesis.AllReduce
open Front Exec

variable {S : Launches} {C : Calls}

theorem CtaBar.before_grid (d : CtaBar) {H : History S C} {P : ∀ t, H.Prefix t}
    (N : History.NormPlans P) (t : S.Thread) (ht : 8 ≤ t.1.val%16) :
    d.pos N t ht < Norm.gridAt t.2.2.val (N t ht).saveAt := by
  cases d <;> simp only [pos,Norm.gridAt,Norm.afterWarp,Norm.afterSync,entry] <;>
    split_ifs <;> omega

namespace Stall
variable (σ : Stall S C) (P : ∀ t, σ.H.Prefix t) (K : History.PushPlans P)
    (N : History.NormPlans P) (d : CtaBar) {t : S.Thread} {e : σ.E}
    {i k j : Nat} {x : Ev Location}

private theorem late_bar (ht : 8 ≤ t.1.val%16)
    (wait : σ.X.WaitsAt σ.D e) (ev : σ.X.ev e = .own t (t,d.pos N t ht) k x)
    (hk : 2 ≤ k) : k = 3 ∧ x = d.wait (S:=S) t (d.told N t ht) := by
  have hit : Record.Has ((P t).recd (d.pos N t ht)) k x := σ.wait_own (P t) wait ev
  rw [d.record N t ht] at hit
  rcases d.later hit hk with ⟨_,rfl⟩|⟨h,_,eq⟩
  · have bl := wait.2.1
    simp [blocks,acc?,ev,CtaBar.arrive,Op.blocks] at bl
  · exact ⟨h,eq⟩

private theorem done_arrival (ht : 8 ≤ t.1.val%16)
    (peer : σ.Finished t ∨ ∃ b, σ.Waiting t b)
    (reached : ∀ e p k x, σ.X.WaitsAt σ.D e → σ.X.ev e = .own t (t,p) k x →
      d.pos N t ht < p ∨ (d.pos N t ht = p ∧ 2 ≤ k)) :
    ∃ a, σ.G.ev a = .own t (t,d.pos N t ht) 2 (d.arrive (S:=S) t (d.told N t ht)) := by
  rcases peer with ⟨_,_,a,ea⟩|⟨b,w,th⟩
  · obtain ⟨p,rfl,_⟩ := σ.H.exit_pos ea
    have lt : d.pos N t ht < p := by
      by_contra! le
      have hit : Record.Has ((P t).recd p) _ .exit := (P t).own (σ.aligned _) ea
      obtain ⟨st,hs,h⟩ := hit.mem
      exact (History.NormPlans.checked (all:=false) N ht
        (lt_of_le_of_lt le (d.before_grid N t ht)) (by simp)).1 st hs h
    exact (P t).earlier (σ.aligned _) ea (d.record N t ht) d.arrival (.inl lt)
  · obtain ⟨u,q,k,y,ev⟩ := blocks_thread w.2.1
    obtain rfl : u = t := by simpa [thOf,ev] using th
    obtain ⟨_,_,_,valid,_⟩ := σ.hx.upTo
    obtain ⟨p,_,rfl,_⟩ := Prog.own_name valid ev
    have lt : d.pos N u ht < p ∨ d.pos N u ht = p ∧ 2 < k := by
      rcases reached _ _ _ _ w ev with h|⟨eq,hk⟩
      · exact .inl h
      · subst p
        exact .inr ⟨rfl,by rw [(σ.late_bar P N d ht w ev hk).1]; decide⟩
    have seen := σ.wait_seen (P u) w ev
    have in_path : d.pos N u ht < (P u).cut := by omega
    obtain ⟨_,act⟩ := (P u).event in_path (d.record N u ht) d.arrival
    exact σ.before_wait w ev lt act

include K in
theorem past_bar (round : σ.Round (2*j+1)) (ht : 8 ≤ t.1.val%16)
    (hk : t.1.val/8 = 2*j+1)
    (reached : ∀ (u : S.Thread) (hu : 8 ≤ u.1.val%16), u.1.val = t.1.val →
      u.2.1.val = t.2.1.val → ∀ e p k x, σ.X.WaitsAt σ.D e → σ.X.ev e = .own u (u,p) k x →
        d.pos N u hu < p ∨ (d.pos N u hu = p ∧ 2 ≤ k))
    (wait : σ.X.WaitsAt σ.D e) (ev : σ.X.ev e = .own t (t,i) k x) :
    d.pos N t ht < i := by
  rcases reached t ht rfl rfl _ _ _ _ wait ev with lt|⟨eq,hk'⟩
  · exact lt
  subst i
  obtain ⟨rfl,rfl⟩ := σ.late_bar P N d ht wait ev hk'
  have B := History.bar_word P (fun u => σ.aligned (P u)) K N d t ht
  have all (u : S.Thread) (cta : σ.H.X.cta u = (t.1.val,t.2.1.val)) :
      ∃ a, σ.G.Arrives (some t.1.val,.bar t.2.1.val (Norm.part d.meeting)) d.form 896 1 u a := by
    rw [σ.H.cta_location] at cta
    obtain ⟨launch,block⟩ := Prod.mk.inj cta
    have hu : 8 ≤ u.1.val%16 := by rw [launch]; exact ht
    obtain ⟨a,ha⟩ := σ.done_arrival P N d hu (round.peers u (by rw [launch,hk]))
      (reached u hu launch block)
    rw [CtaBar.arrive,History.bar,launch,block] at ha
    exact ⟨a,_,_,_,ha⟩
  obtain ⟨a,ha⟩ := σ.done_arrival P N d ht (round.peers t hk) (reached t ht rfl rfl)
  have phase : ((d.told N t ht).own 2).phase = 0 := by
    rw [CtaBar.arrive,History.bar] at ha
    have arrive : σ.H.X.Arrives (some t.1.val,.bar t.2.1.val (Norm.part d.meeting))
        d.form 896 1 t a := ⟨_,_,_,ha⟩
    have eq := B.phase σ.H.ok arrive
    change (σ.G.rv a).phase = 0 at eq
    simpa [rv,acc?,ha,Op.rv?] using eq
  have blocked := round.blocked t hk e ⟨wait,by simp [thOf,ev]⟩
  rw [CtaBar.wait,History.bar,phase] at ev
  exact (σ.bar_answer B (σ.H.cta_location t) all ⟨_,_,_,ev⟩ blocked).elim

end Stall
end Lachesis.AllReduce
#print axioms Lachesis.AllReduce.Stall.past_bar
