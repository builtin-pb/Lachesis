import Kernels.MoeDispatch.Exchange.Combine
import Kernels.MoeDispatch.Exchange.Pending
import Kernels.MoeDispatch.Exchange.Progress

/-! # No stalled combine lane can be waiting for a remote announcement

Consider the matching lane in block zero on the sending rank.
Whether it is at its own spin, waiting later in its walk or exited,
it has passed the store. The other blocks have no sending duty.
-/

namespace Lachesis.Dispatch.Stall
open Front Exec Exchange

variable {S : Launches} {C : Calls} (σ : Stall S C)

def Fronts : Prop :=
  ∀ t : S.Thread, t.1.val/8%6 = 5 →
    ∃ (allow : Record → Prop) (P : σ.H.Prefix t allow), ∃ n, P.Aligned ∧
      Nonempty (Combine.Prelude P (t.1.val%8) n t.2.1.val t.2.2.val) ∧
      ∀ {b i k y}, σ.X.WaitsAt σ.D b → σ.X.ev b = .own t (t,i) k y → i < P.cut

variable {σ} {t : S.Thread} {b : σ.E} {i k : Nat} {y : Ev Location}

private theorem prior_event {allow : Record → Prop} {P : σ.H.Prefix t allow} {q l z}
    (wait : σ.X.WaitsAt σ.D b) (hb : σ.X.ev b = .own t (t,i) k y) (seen : i < P.cut)
    (lt : q < i) (word : (P.recd q).own[l]? = some [z]) :
    ∃ e, σ.H.X.ev e = .own t (t,q) l z := by
  have recd : (σ.runs t)[q]? = some (P.recd q) := P.agree q (lt.trans seen)
  exact σ.before_wait wait hb (.inl lt) (j:=0) (by rw [ownAt,recd,Option.bind_some,word]; rfl)

namespace Round
variable {n : Nat} (ρ : σ.Round n) (B : σ.Fronts)

include ρ B

theorem announced {j s r : Nat} (hn : 6*j+5 = n) (hj : j < C.count) (hs : s < 8) (hr : r < 8) :
    ∃ w, Announced σ.H j s r w := by
  obtain ⟨v,idx,hx,rfl⟩ := Combines.lane σ.H hj hr hs
  have hv : v.1.val/8 = n := by unfold launch at idx; omega
  obtain ⟨_,P,_,pa,⟨p⟩,seen⟩ := B v (by omega)
  have pos : entry v.1.val+14+17+1 < Combine.checkAt v.2.1.val v.2.2.val (entry v.1.val+14) := by
    simp only [Combine.checkAt,Combine.acquireAt,Combine.pollStart,hx,hr,show v.2.2.val < 32 by omega,
      true_and,ite_true]
    omega
  rcases ρ.peers v hv with done|⟨b,wait,vt⟩
  · obtain ⟨q,k,e,he⟩ := done
    obtain ⟨m,rfl,_⟩ := σ.H.exit_pos he
    have bound := History.Prefix.exit_lower pa he p.front
    obtain ⟨w,hw,_⟩ := previous pa he (by omega) (p.store hr hx)
    exact ⟨w,hs,hr,v,idx,hx,rfl,_,hw⟩
  obtain ⟨u,q,k,y,ev⟩ := blocks_thread wait.2.1
  have same : u = v := by simpa [thOf,ev] using vt
  subst u
  obtain ⟨_,_,_,name,_⟩ := σ.hx.upTo
  obtain ⟨m,_,rfl,_⟩ := Prog.own_name name ev
  have hi := seen wait ev
  have lt : entry v.1.val+14+17 < m := by
    by_cases short : m < Combine.checkAt v.2.1.val v.2.2.val (entry v.1.val+14)
    · obtain ⟨_,eq,_⟩ := p.pending ev wait hi short
      rw [Combine.pollStart,ite_eq_left ⟨hx,hr⟩] at eq
      omega
    omega
  obtain ⟨w,hw⟩ := prior_event wait ev hi lt (p.store hr hx)
  exact ⟨w,hs,hr,v,idx,hx,rfl,_,hw⟩

theorem combine_front (D : Exchange.Side σ.H 0) (K : Clock σ.H)
    (A : Combines σ.H) (cov : Covered σ.H 1 (Announced σ.H))
    (here : t.1.val/8 = n) (phase : t.1.val/8%6 = 5)
    (wait : σ.X.WaitsAt σ.D b) (hb : σ.X.ev b = .own t (t,i) k y) :
    Combine.checkAt t.2.1.val t.2.2.val (entry t.1.val+14) ≤ i := by
  by_contra! lt
  obtain ⟨_,P,_,pa,⟨p⟩,seen⟩ := B t phase
  obtain ⟨hs,rfl,rfl,rfl⟩ := p.pending hb wait (seen wait hb) lt
  have hr : t.1.val%8 < 8 := Nat.mod_lt _ (by decide)
  have eq : t.1.val/8/6 = t.1.val/48 := Nat.div_div_eq_div_mul _ 8 6
  have idx : t.1.val = launch (t.1.val/48) 5 (t.1.val%8) := by unfold launch; omega
  have early : entry t.1.val+14+5 < Combine.pollStart t.2.1.val t.2.2.val (entry t.1.val+14)+8 := by
    unfold Combine.pollStart
    split <;> omega
  obtain ⟨e,ev⟩ := prior_event wait hb (seen wait hb) early (p.phase hs)
  have value := K.phase (j:=t.1.val/48) (s:=5) hr idx (by decide) (by decide) ev
    (past pa ev (by omega) p.waited)
  rw [reply,value,Val.loaded,Nat.mod_eq_of_lt (tag_lt _ _)] at hb
  obtain ⟨w,hw⟩ := ρ.announced B (by omega) (σ.H.contract.bound t.1) hs hr
  refine ρ.spin (Exchange.Side.both D (A.side K cov)) (w:=w) (i:=2*(t.1.val/48)+1)
    (q:=(t,Combine.pollStart t.2.1.val t.2.2.val (entry t.1.val+14)+8)) (k:=1) (v:=p.s.own 1)
    here (by rwa [combine]) hs hr wait ?_ ?_
  · rw [combine_offset]
    exact hb
  rw [Exchange.Side.c_sent]
  exact hw

end Round
end Lachesis.Dispatch.Stall
#print axioms Lachesis.Dispatch.Stall.Round.combine_front
