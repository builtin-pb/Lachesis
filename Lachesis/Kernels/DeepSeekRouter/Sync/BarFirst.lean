import Kernels.DeepSeekRouter.Sync.BarPath

/-! # The first CTA barrier separates clearing from counting

The first arrival of the clearing lane has ordinal zero. A later access
of a counting lane brings in that arrival, even when the second lane
has already passed more barriers. -/

namespace Lachesis.Router.History
open Front Exec

variable {gate : Gate} {S : Launches} {left right : Launched} (H : History gate S left right)
    {t u : S.Thread} {a b e : H.E} {i j k l p q : Nat} {x y : Ev Location}

theorem sync_access (t : S.Thread) (hl : H.X.In e ((S.prog.env t).bar 0)) (hi : ¬H.X.IsInit e) :
    H.X.Reads e ∧ H.X.obj e ∧ H.X.fp e = [(S.prog.env t).bar 0] := by
  obtain ⟨_,_,_,_,⟨_,ev⟩|⟨_,_,ev⟩⟩ := H.bar_events t hl hi
  · simp [Exec.Reads,obj,acc?,fp_own ev,ev,bar,Ev.fp,Op.reads,Op.obj,Upd.obj,Launches.byte_own]
  · simp [Exec.Reads,obj,acc?,fp_own ev,ev,bar,Ev.fp,Op.reads,Op.obj,Cond.obj,Launches.byte_own]

theorem bar_safe (t : S.Thread) :
    ¬H.X.RaceAt ((S.prog.env t).bar 0) ∧ H.X.FedAt ((S.prog.env t).bar 0) := by
  constructor
  · rintro ⟨a,d,_,_,ha,hd,la,ld,_,ne,_⟩
    obtain ⟨_,oa,fa⟩ := H.sync_access t la ha
    obtain ⟨_,od,fd⟩ := H.sync_access t ld hd
    exact ne (.inr ⟨oa,od,by simp [SameFp,In,fa,fd]⟩)
  · intro a d _ ha no la
    exact (Bool.false_ne_true (no.symm.trans (H.sync_access t la ha).2.1)).elim

theorem first_bar_path (ha : H.X.ev a = .own t (t,i) k x) (hb : H.X.ev b = .own u (u,j) l y)
    (hk : t.1 = u.1) (hc : t.2.1.val = u.2.1.val)
    (hp : H.barAt t p) (first : H.barIndex t p = 0) (left : i < p)
    (hq : H.barAt u q) (right : q < j)
    (ta : H.X.tcgen05 a = false := by simp [tcgen05, *])
    (tb : H.X.tcgen05 b = false := by simp [tcgen05, *]) : H.X.BasePath a b := by
  have pos : 0 < H.barIndex u j := Nat.lt_of_le_of_lt (Nat.zero_le _) (H.barIndex_lt u hq right)
  obtain ⟨c,arr,ord,path⟩ := H.prior_arrival hb hk hc pos tb
  obtain ⟨n,_,atN,tag,_,he⟩ := H.bar_arrival u arr
  have eq := H.barIndex_unique t atN hp (tag.symm.trans (ord.trans first.symm))
  have po := H.po ha he (.inl (by omega))
  exact (CausalPo.ordinary po ta (by simp [tcgen05,he])).base.trans path

theorem first_bar_cause (ha : H.X.ev a = .own t (t,i) k x) (hb : H.X.ev b = .own u (u,j) l y)
    (hk : t.1 = u.1) (hc : t.2.1.val = u.2.1.val)
    (hp : H.barAt t p) (first : H.barIndex t p = 0) (left : i < p)
    (hq : H.barAt u q) (right : q < j)
    (ta : H.X.tcgen05 a = false := by simp [tcgen05, *])
    (tb : H.X.tcgen05 b = false := by simp [tcgen05, *])
    (pa : H.X.proxy a = .generic := by simp [proxy, *])
    (pb : H.X.proxy b = .generic := by simp [proxy, *])
    (ad : H.X.address a = H.X.address b := by simp [address,Ev.fp, *]) :
    H.X.Cause a b :=
  H.ok.base_cause (H.first_bar_path ha hb hk hc hp first left hq right ta tb) pa pb ad

theorem indexed_bar_path (ha : H.X.ev a = .own t (t,i) k x) (hb : H.X.ev b = .own u (u,j) l y)
    (hk : t.1 = u.1) (hc : t.2.1.val = u.2.1.val)
    (hp : H.barAt t p) (eq : H.barIndex t p = H.barIndex u q) (left : i < p)
    (hq : H.barAt u q) (right : q < j)
    (ta : H.X.tcgen05 a = false := by simp [tcgen05, *])
    (tb : H.X.tcgen05 b = false := by simp [tcgen05, *]) : H.X.BasePath a b := by
  obtain ⟨c,arr,ord,path⟩ := H.prior_arrival hb hk hc (H.barIndex_lt u hq right) tb
  obtain ⟨n,_,atN,tag,_,he⟩ := H.bar_arrival u arr
  have same := H.barIndex_unique t atN hp (tag.symm.trans (ord.trans eq.symm))
  have po := H.po ha he (.inl (by omega))
  exact (CausalPo.ordinary po ta (by simp [tcgen05,he])).base.trans path

theorem indexed_bar_cause (ha : H.X.ev a = .own t (t,i) k x) (hb : H.X.ev b = .own u (u,j) l y)
    (hk : t.1 = u.1) (hc : t.2.1.val = u.2.1.val)
    (hp : H.barAt t p) (eq : H.barIndex t p = H.barIndex u q) (left : i < p)
    (hq : H.barAt u q) (right : q < j)
    (ta : H.X.tcgen05 a = false := by simp [tcgen05, *])
    (tb : H.X.tcgen05 b = false := by simp [tcgen05, *])
    (pa : H.X.proxy a = .generic := by simp [proxy, *])
    (pb : H.X.proxy b = .generic := by simp [proxy, *])
    (ad : H.X.address a = H.X.address b := by simp [address,Ev.fp, *]) :
    H.X.Cause a b :=
  H.ok.base_cause (H.indexed_bar_path ha hb hk hc hp eq left hq right ta tb) pa pb ad

end Lachesis.Router.History
