import Kernels.FA4SplitContext.W15Halt

/-! # Every lane in W15 gets past the last election -/

namespace Lachesis.FA4SplitContext.W15
open Front Flow Prepare
variable {c : Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {σ : Stall c S p f a} {x stop : Nat} {live : Bool}

theorem at_lane (H : History c S p f a) (ht : t.1.val = 1)
    {l : Nat} (small : l < 512) :
    ∃ u : S.Thread, u.1.val=1 ∧ u.2.1.val=t.2.1.val ∧ u.2.2.val=l := by
  have fit : l < S.launches[t.1].ℓ.nthreads := by
    rw [KLaunch.nthreads,(Tile.geometry H ht).2.1]
    exact small
  exact ⟨⟨t.1,t.2.1,⟨l,fit⟩⟩,ht,rfl,rfl⟩

theorem chosen (H : History c S p f a) (ht : t.1.val = 1) :
    ∃ u : S.Thread, Chosen S f t.2.1.val u := by
  let l := Fin.ofNat 32 (f.ℓ.leader t.2.1.val 15 full)
  obtain ⟨u,hu,ux,tid⟩ := at_lane H ht (l:=480+l.val) (by omega)
  refine ⟨u,hu,ux,by omega,?_⟩
  change l = _
  apply Fin.ext
  rw [Tile.lane,tid]
  omega

def Every (S : Launches) (x : Nat) (P : S.Thread → Prop) :=
  ∀ u : S.Thread, u.1.val=1 → u.2.1.val=x → u.2.2.val/32=15 → P u

theorem unanimous
    (progress : Every S x (fun u => Short σ.H u stop ∨ Reached σ u live stop)) :
    Every S x (fun u => Reached σ u live stop) := by
  classical
  have ready : ¬∃ m, 6 ≤ m ∧ m < stop ∧ Missing σ.H x m := by
    intro bad
    obtain ⟨lo,hi,deny⟩ := Nat.find_spec bad
    apply deny
    intro u hu ux warp
    rcases progress u hu ux warp with ⟨n,hn,lt,thru,no⟩|ok
    · have le : Nat.find bad ≤ n := Nat.find_min' bad ⟨hn,lt,ux ▸ no⟩
      exact thru _ lo (Nat.lt_succ_of_le le)
    exact ok.exchanges _ lo hi
  intro u hu ux warp
  refine (progress u hu ux warp).resolve_left ?_
  rintro ⟨n,hn,lt,_,no⟩
  exact ready ⟨n,hn,lt,ux ▸ no⟩

theorem Adjusting.of_same (ready : Adjusting σ t) (ht : t.1.val = 1)
    (warp : t.2.2.val/32 = 15) {u : S.Thread}
    (hu : u.1.val=1) (ux : u.2.1.val=t.2.1.val) (uw : u.2.2.val/32=15) :
    Adjusting σ u := by
  intro v hv vx vw
  exact ready v (hv.trans (Fin.ext (hu.trans ht.symm))) (vx.trans ux)
    (vw.trans (uw.trans warp.symm))

variable (D : Domains σ.H) (G : Setup σ.H) (R : Returns σ.H)
  (rnd : σ.Round 1) (ht : t.1.val = 1) (warp : t.2.2.val/32 = 15)
  (ready : Adjusting σ t)
include D G R rnd ht warp ready

theorem all_reached :
    ∃ n, Every S t.2.1.val (fun u => Reached σ u (decide (t.2.1.val < c.tickets c.batch)) n) := by
  by_cases active : t.2.1.val < c.tickets c.batch
  · rw [decide_eq_true active]
    obtain ⟨b,⟨hb,lo,hi⟩,_⟩ := Call.request_of_ticket active
    obtain ⟨j,hj,answer⟩ := ticket σ.frame D G active
    refine ⟨next b+8+1,unanimous ?_⟩
    intro u hu ux uw
    have lower : c.tickets b ≤ u.2.1.val := ux.symm ▸ lo
    have upper : u.2.1.val < c.tickets (b+1) := ux.symm ▸ hi
    have work : u.2.1.val < c.tickets c.batch := ux.symm ▸ active
    have ans : Answer σ.H u.2.1.val j := ux.symm ▸ answer
    obtain ⟨z,run⟩ := σ.H.issued.1 u
    obtain ⟨P⟩ := segment (Tile.issued_live σ.H hu uw hb lower upper hj) run
    exact halt D G R rnd hu uw (ready.of_same ht warp hu ux uw)
      (track_live σ.frame D hu uw work ans)
      (P:=P) (finished σ.frame D G hu uw P hb lower upper hj ans)
  rw [decide_eq_false active]
  refine ⟨13,unanimous ?_⟩
  intro u hu ux uw
  have inactive : c.tickets c.batch ≤ u.2.1.val := by omega
  obtain ⟨z,run⟩ := σ.H.issued.1 u
  obtain ⟨P⟩ := segment (Tile.issued_idle σ.H hu uw inactive) run
  exact halt D G R rnd hu uw (ready.of_same ht warp hu ux uw)
    (track_idle σ.H σ.frame D hu inactive)
    (P:=P) (resting σ.frame D hu uw P inactive)

theorem settled :
    (t.2.1.val < c.tickets c.batch →
      (∃ e, Arrived σ.H t.2.1.val false e) ∧ (∃ e, Return σ.H t e)) ∧
    ((t.2.1.val < c.tickets c.batch → (arrivals σ.H t.2.1.val true).card = 512) →
      σ.Finished t) := by
  obtain ⟨_,all⟩ := all_reached D G R rnd ht warp ready
  have self := all t ht rfl warp
  obtain ⟨u,hu,ux,uw,win⟩ := chosen σ.H ht
  have post (h : t.2.1.val < c.tickets c.batch) : Posted σ.H t.2.1.val := by
    have sent := (all u hu ux uw).posted (decide_eq_true h)
    rw [Released,ux] at sent
    exact sent win
  refine ⟨fun h => ⟨post h,self.returned (decide_eq_true h) (post h)⟩,fun enough =>
    self.finish (fun ok => ⟨post (of_decide_eq_true ok),enough (of_decide_eq_true ok)⟩)⟩

end Lachesis.FA4SplitContext.W15

#print axioms Lachesis.FA4SplitContext.W15.settled
