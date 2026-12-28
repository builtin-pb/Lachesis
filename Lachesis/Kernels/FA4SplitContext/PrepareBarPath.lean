import Kernels.FA4SplitContext.PrepareBarWord
import Proofs.Kit.Path

/-! # A block barrier between two accesses

The later access brings the preceding wait at the earlier access's
ordinal into the graph. That wait counted its entire CTA, in particular
the other thread's arrival after the earlier access. The resulting path
applies to any ordinary thread events. To obtain causality we also use
the endpoints' proxy and address, as required for a launch stream.
-/

namespace Lachesis.FA4SplitContext.History
open Front Exec
variable {S : Launches} {call : Call} {A B C : Launched} (H : History call S A B C) {a b : H.E} {t u : S.Thread}
    {i j k l : Nat} {x y : Ev (Option Nat × Loc)}

variable {κ : Fin S.launches.length} (G : H.Barriers κ) (ht : u.1.val = κ.val)
include G ht

theorem prior_arrival {r : Nat} (hb : H.X.ev b = .own u (u,j) l y)
    (hk : t.1 = u.1) (hc : t.2.1.val = u.2.1.val)
    (lt : r < H.barIndex u j)
    (tb : H.X.tcgen05 b = false := by simp [tcgen05, *]) :
    ∃ c, H.X.Arrives ((S.prog.env u).bar 0) 0 (S.prog.env u).ctaSize
        (Lachesis.weight (S.prog.env t)) t c ∧ H.barOrdinal c = r ∧ H.X.BasePath c b := by
  let lone : (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host).Lone
      ((S.prog.env u).bar 0) := by rw [bar]; infer_instance
  obtain ⟨p,hp,⟨pc,m,v,hr⟩,eq⟩ := H.barIndex_before u lt
  have wait : ownAt H.runs u p 3 0 = some (.acc ⟨[(S.prog.env u).bar 0],
      .read (.strong .acquire .cta) (.wait (.past (v.own 2).phase)) (v.own 3)⟩) := by
    rw [ownAt,hr]; rfl
  obtain ⟨w,hw⟩ := H.earlier hb (.inl hp) wait
  have ar : ownAt H.runs u p 2 0 = some (.acc ⟨[(S.prog.env u).bar 0],
      .rmw (.strong (.relaxed,.release) .cta) (.bar (0,none) 0 (S.prog.env u).ctaSize
        (Lachesis.weight (S.prog.env u))) none (v.own 2)⟩) := by
    rw [ownAt,hr]; rfl
  obtain ⟨z,hz⟩ := H.earlier hw (.inr ⟨rfl,by decide⟩) ar
  have phase := (H.barWord u G ht).phase H.ok (t := u) (a := z) ⟨_,_,_,hz⟩
  have tag : (v.own 2).phase = H.barIndex u p := by
    simpa [rv,acc?,Op.rv?,barOrdinal,hz] using phase
  have hw' : H.X.WaitsOn ((S.prog.env u).bar 0) (H.barIndex u p) u w := by
    rw [← tag]
    exact ⟨_,_,_,hw⟩
  rw [eq] at hw'
  have B := H.barWord u G ht
  obtain ⟨c,arr,ord⟩ := B.arrived H.ok hw' t (by rw [H.cta_location,hc,hk])
  have sw := B.sync H.ok arr hw' ord.le
  obtain ⟨_,_,_,_,_,he⟩ := H.bar_arrival u G ht arr
  have wb := CausalPo.ordinary (H.po hw hb (.inl hp)) (by simp [tcgen05,hw]) tb
  exact ⟨c,arr,ord,(sw.base (not_restrictedFence_acc he)
    (not_restrictedFence_acc hw)).trans wb.base⟩

theorem arrival_before (hb : H.X.ev b = .own u (u,j) l y)
    (hk : t.1 = u.1) (hc : t.2.1.val = u.2.1.val) (lt : 0 < H.barIndex u j)
    (tb : H.X.tcgen05 b = false := by simp [tcgen05, *]) :
    ∃ i k x e, H.barAt t i ∧ H.X.ev e = .own t (t,i) k x := by
  obtain ⟨e,arr,_⟩ := H.prior_arrival G ht hb hk hc lt tb
  obtain ⟨i,_,hi,_,_,he⟩ := H.bar_arrival u G ht arr
  exact ⟨i,_,_,e,hi,he⟩

theorem bar_path (ha : H.X.ev a = .own t (t,i) k x) (hb : H.X.ev b = .own u (u,j) l y)
    (hk : t.1 = u.1) (hc : t.2.1.val = u.2.1.val)
    (lt : H.barIndex t i < H.barIndex u j) (na : ¬H.barAt t i)
    (ta : H.X.tcgen05 a = false := by simp [tcgen05, *])
    (tb : H.X.tcgen05 b = false := by simp [tcgen05, *]) : H.X.BasePath a b := by
  obtain ⟨c,arr,ord,cb⟩ := H.prior_arrival G ht hb hk hc lt tb
  obtain ⟨n,_,atN,tag,_,he⟩ := H.bar_arrival u G ht arr
  have after : i < n := by
    rcases Nat.lt_trichotomy i n with h|rfl|h
    · exact h
    · exact (na atN).elim
    · exact ((H.barIndex_lt t atN h).ne (tag.symm.trans ord)).elim
  have ac := CausalPo.ordinary (H.po ha he (.inl after)) ta (by simp [tcgen05,he])
  exact ac.base.trans cb

theorem bar_cause (ha : H.X.ev a = .own t (t,i) k x) (hb : H.X.ev b = .own u (u,j) l y)
    (hk : t.1 = u.1) (hc : t.2.1.val = u.2.1.val)
    (lt : H.barIndex t i < H.barIndex u j) (na : ¬H.barAt t i)
    (ta : H.X.tcgen05 a = false := by simp [tcgen05, *])
    (tb : H.X.tcgen05 b = false := by simp [tcgen05, *])
    (pa : H.X.proxy a = .generic := by simp [proxy, *])
    (pb : H.X.proxy b = .generic := by simp [proxy, *])
    (ad : H.X.address a = H.X.address b := by simp [address,Ev.fp, *]) :
    H.X.Cause a b :=
  H.ok.base_cause (H.bar_path G ht ha hb hk hc lt na ta tb) pa pb ad

end Lachesis.FA4SplitContext.History
