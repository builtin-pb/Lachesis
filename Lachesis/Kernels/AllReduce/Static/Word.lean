import Kernels.AllReduce.Static.Record
import Kernels.AllReduce.Bar.Order

/-! # The unique store and the barrier that publishes it

A fetch in a prefix suffices. Its thread passed the CTA wait, so all
896 arrivals are present, including the one of the responsible writer.
-/

namespace Lachesis.AllReduce.History
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C} {P : ∀ t, H.Prefix t}
  {N : NormPlans P} {t u : S.Thread} {ht : 8 ≤ t.1.val%16} {hu : 8 ≤ u.1.val%16}
  {a e : H.E} {l : Location}

private theorem store_once (aligned : ∀ t, (P t).Aligned)
    (x : WarpStore N t ht a) (y : WarpStore N t ht e) : a = e := by
  obtain ⟨name,inj,_,valid,_⟩ := H.graph
  have one {b} (h : WarpStore N t ht b) :
      name b = .own t ((N t ht).saveAt+61+15+5) 0 0 := by
    obtain ⟨n,j,eq,hname,hit⟩ := Prog.own_name valid h.2
    obtain rfl : (N t ht).saveAt+61+15+5 = n := (Prod.mk.inj eq).2
    rw [ownAt,(P t).agree _ ((P t).seen (aligned t) h.2),(N t ht).store_record h.1,
      Option.bind_some] at hit
    cases j
    · exact hname
    · simp [Norm.subtotal,writeVec,sharedVec] at hit
  exact inj ((one x).trans (one y).symm)

theorem WarpStore.unique (x : WarpStore N t ht a) (y : WarpStore N u hu e)
    (aligned : ∀ t, (P t).Aligned) (ha : H.X.In a l) (he : H.X.In e l) : a = e := by
  rw [In,x.fp,sharedBytes.mem] at ha
  rw [In,y.fp,sharedBytes.mem] at he
  obtain ⟨d,hd,rfl⟩ := ha
  obtain ⟨z,hz,eq⟩ := he
  simp only [Prod.mk.injEq,Option.some.injEq,Loc.byte.injEq,true_and,and_true] at eq
  have lane := x.1
  have lane' := y.1
  obtain rfl := thread_ext (t:=t) (u:=u) eq.1 eq.2.1 (by omega)
  exact store_once aligned x y

private theorem store_prior (aligned : ∀ t, (P t).Aligned) (K : PushPlans P)
    (f : WarpFetch N u hu e) (hk : t.1.val = u.1.val) (hc : t.2.1.val = u.2.1.val)
    (hl : t.2.2.val = 32*(u.2.2.val%32)) :
    ∃ a, WarpStore N t ht a ∧ H.X.fp a = H.X.fp e ∧ H.X.Cause a e := by
  have lane : t.2.2.val%32 = 0 := by omega
  have earlier : (N t ht).saveAt+61+15+5 < CtaBar.sums.pos N t ht := by
    simp [CtaBar.pos,Norm.atSync,lane]
  have later : CtaBar.sums.pos N u hu < Norm.atSync u.2.2.val ((N u hu).saveAt+61+15)+8 :=
    Nat.lt_add_of_pos_right (by decide)
  obtain ⟨w,hw⟩ := (P u).earlier (aligned u) f.2 (CtaBar.sums.record N u hu)
    (CtaBar.sums.awaited rfl) (.inl later)
  unfold CtaBar.wait at hw
  have W : H.X.WaitsOn (some u.1.val,.bar u.2.1.val (Norm.part CtaBar.sums.meeting))
      ((CtaBar.sums.told N u hu).own 2).phase u w := by
    rw [bar] at hw
    exact ⟨_,_,_,hw⟩
  have B := bar_word P aligned K N .sums u hu
  obtain ⟨z,hz,_⟩ := B.arrived H.ok W t (by rw [H.cta_location,hk,hc])
  have he := bar_arrival P aligned K N ht hz
  obtain ⟨a,ha⟩ := (P t).earlier (aligned t) he ((N t ht).store_record lane) (b:=0)
    ⟨0,rfl⟩ (.inl earlier)
  have store : WarpStore N t ht a := ⟨lane,ha⟩
  have base := bar_shared P aligned K N ht hu hk hc store.2 f.2 earlier later
    (by simp [tcgen05,store.2]) (by simp [tcgen05,f.2])
  have same : H.X.fp a = H.X.fp e := by
    rw [store.fp,f.fp,hk,hc,hl,Nat.mul_div_cancel_left _ (by decide : 0 < 32)]
  refine ⟨a,store,same,base.reach.cause (H.ok.base_ne base) ?_ ?_ ?_⟩
  · rw [proxy,store.2]
  · rw [proxy,f.2]
  · rw [address_own store.2,address_own f.2]
    simp only [Ev.fp,hk,hc,hl,Nat.mul_div_cancel_left _ (by decide : 0 < 32)]

theorem WarpFetch.prior (f : WarpFetch N u hu e)
    (aligned : ∀ t, (P t).Aligned) (K : PushPlans P) :
    ∃ (t : S.Thread) (ht : 8 ≤ t.1.val%16) (a : H.E), t.1.val = u.1.val ∧
      t.2.1.val = u.2.1.val ∧ t.2.2.val = 32*(u.2.2.val%32) ∧
      WarpStore N t ht a ∧ H.X.fp a = H.X.fp e ∧ H.X.Cause a e := by
  have lane := f.1
  obtain ⟨t,⟨hk,hc,hl⟩,_⟩ := H.contract.norm_thread (H.contract.row_at u.1) (q:=u.1.val%8)
    (by omega) (H.norm_dims u hu).1 (lane:=32*(u.2.2.val%32)) (by omega)
  have id : t.1.val = u.1.val := by unfold norm at hk; omega
  have ht : 8 ≤ t.1.val%16 := by omega
  obtain ⟨a,s,fp,cause⟩ := store_prior (ht:=ht) aligned K f id hc hl
  exact ⟨t,ht,a,id,hc,hl,s,fp,cause⟩

end Lachesis.AllReduce.History
