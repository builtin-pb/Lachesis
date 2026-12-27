import Kernels.AllReduce.Bar.Word

/-! # What the two barriers publish

The CTA wait before the counter increment hears all 896 lanes' arrivals, thus all reads of the control words precede the increment. The later wait before the subtotal loads hears the 28 stores, along with the other 868 arrivals. -/

namespace Lachesis.AllReduce.History
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C}
    {t u : S.Thread} {a b : H.E} {i j k l : Nat} {x y : Ev Location}
    (P : ∀ t, H.Prefix t) (aligned : ∀ t, (P t).Aligned) (K : PushPlans P) (N : NormPlans P)

include aligned N in
private theorem control_load (ht : 8 ≤ t.1.val%16)
    (ha : H.X.ev a = .own t (t,entry t.1.val+20) k x) : H.X.tcgen05 a = false := by
  have hit : Record.Has ((P t).recd (entry t.1.val+20)) k x := (P t).own (aligned t) ha
  rw [(N t ht).control] at hit
  obtain ⟨st,hs,hx⟩ := hit.mem
  obtain rfl := List.mem_singleton.mp hs
  obtain ⟨⟨_,_⟩,_,rfl⟩ := List.mem_map.mp hx
  simp [tcgen05,ha]

include aligned N in
private theorem add_edge (ht : 8 ≤ t.1.val%16) (lane : t.2.2.val = 0)
    (ha : H.X.ev a = .own t (t,entry t.1.val+52) 0 (.issue .elem))
    (hb : H.X.issueOf b = some a) : H.X.IssueEdge a b := by
  refine ⟨?_,hb⟩
  cases ev : H.X.ev b with
  | init | own => simp [issueOf,ev] at hb
  | unit y v =>
    obtain rfl : y = a := by simpa [issueOf,ev] using hb
    obtain ⟨_,_,_,valid,_⟩ := H.graph
    obtain ⟨s,p,d,k,r,raw,_,hr,hu,ny,eq⟩ := Prog.unit_name valid ev
    obtain ⟨q,l,ep,ey,_⟩ := Prog.own_name valid ha
    rw [ey] at ny
    cases ny
    obtain rfl : entry t.1.val+52 = p := (Prod.mk.inj ep).2
    have same := Option.some.inj (((P t).agree _ ((P t).seen (aligned t) ha)).symm.trans hr)
    rw [← same,((N t ht).increment lane).2] at hu
    cases d <;> cases k <;> simp [countAdd] at hu
    subst raw
    obtain ⟨fp,op⟩ := v
    cases op <;> simp [Op.mapR] at eq
    obtain ⟨_,_,rfl,_⟩ := eq
    simp [obj,acc?,ev,Op.obj,Upd.obj]

include aligned K

theorem bar_path (d : CtaBar) (ht : 8 ≤ t.1.val%16) (hu : 8 ≤ u.1.val%16)
    (hk : t.1.val = u.1.val) (hc : t.2.1.val = u.2.1.val)
    (ha : H.X.ev a = .own t (t,i) k x) (hb : H.X.ev b = .own u (u,j) l y)
    (hi : i < d.pos N t ht) (hj : d.pos N u hu < j)
    (waits : d.waits u.2.2.val)
    (ta : H.X.tcgen05 a = false) (tb : H.X.tcgen05 b = false) : H.X.BasePath a b := by
  obtain ⟨w,hw⟩ := (P u).earlier (aligned u) hb (d.record N u hu) (d.awaited waits) (.inl hj)
  unfold CtaBar.wait at hw
  have W : H.X.WaitsOn (some u.1.val,.bar u.2.1.val (Norm.part d.meeting))
      ((d.told N u hu).own 2).phase u w := by
    rw [bar] at hw
    exact ⟨_,_,_,hw⟩
  have B := bar_word P aligned K N d u hu
  obtain ⟨z,hz,ord⟩ := B.arrived H.ok W t (by rw [H.cta_location,hk,hc])
  have sw := B.sync H.ok hz W ord.le
  have he := bar_arrival P aligned K N ht hz
  unfold CtaBar.arrive at he
  have first := CausalPo.ordinary (H.po ha he (.inl hi)) ta (by simp [tcgen05,he])
  have last := CausalPo.ordinary (H.po hw hb (.inl hj)) (by simp [tcgen05,hw]) tb
  exact first.base.trans ((sw.base (not_restrictedFence_acc he) (not_restrictedFence_acc hw)).trans last.base)

include N in
theorem bar_ordered : H.BlockOrdered := by
  intro t u a b z k x ht hk hc lane ha hb issue
  have hu : 8 ≤ u.1.val%16 := hk ▸ ht
  have path := bar_path P aligned K N .count ht hu hk hc ha hb
    (by simp [CtaBar.pos]) (by simp [CtaBar.pos]) (by rw [lane]; rfl)
    (control_load P aligned N ht ha) (by rw [tcgen05,hb]; rfl)
  exact path.trans (add_edge P aligned N hu lane hb issue).base

theorem bar_shared (ht : 8 ≤ t.1.val%16) (hu : 8 ≤ u.1.val%16)
    (hk : t.1.val = u.1.val) (hc : t.2.1.val = u.2.1.val)
    (ha : H.X.ev a = .own t (t,i) k x) (hb : H.X.ev b = .own u (u,j) l y)
    (hi : i < Norm.atSync t.2.2.val ((N t ht).saveAt+61+15))
    (hj : Norm.atSync u.2.2.val ((N u hu).saveAt+61+15) < j)
    (ta : H.X.tcgen05 a = false := by simp [tcgen05, *])
    (tb : H.X.tcgen05 b = false := by simp [tcgen05, *]) : H.X.BasePath a b :=
  bar_path P aligned K N .sums ht hu hk hc ha hb hi hj rfl ta tb

end Lachesis.AllReduce.History
#print axioms Lachesis.AllReduce.History.bar_ordered
#print axioms Lachesis.AllReduce.History.bar_shared
