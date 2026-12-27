import Kernels.MoeDispatch.Exchange.Transfer

/-! # Reading the return area, then reusing both arrays

The in-flight grids E and T send their own accesses through the alias
fence of combine. Old reads in combine reach the next E and T by the
next dispatch exchange.
-/

namespace Lachesis.Dispatch.Exchange.Fences
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C} {F : Flags H} (U : Fences F)
    {j k r s : Nat} {t u : S.Thread} {a b w : H.E}
include U

/-- The combine sender waits for the two producers of return rows.
Capture the alias fence itself for reads using a different address. -/
theorem contribution (hs : s < 8)
    (ha : H.X.thOf a = some u) (owner : u.1.val = launch j 3 s ∨ u.1.val = launch j 4 s)
    (hw : F.sent (2*j+1) s r w) :
    ∃ d f t q k, H.X.AfterGrid a d ∧ H.X.BasePath d f ∧
      H.X.ev f = .own t q k (.fence .aliased) ∧ H.X.BasePath f w := by
  obtain ⟨f,t,q,k,hf,past,po⟩ := U.combine hw
  obtain ⟨z,_,_,idx,ev⟩ := F.posts hw
  have ft : H.X.thOf f = some t := by simp [thOf,hf]
  have tw : H.X.thOf w = some t := (po_thread po).symm.trans ft
  have same : z = t := by simpa [thOf,ev] using tw
  subst z
  rw [Exchange.combine] at idx
  have flight : u.1.val ∈ S.launches[t.1].inFlight := by
    apply (H.contract.inFlight _ _).mpr
    unfold launch at idx owner
    omega
  obtain ⟨d,wait,kind,_,later⟩ := H.grid_wait ft past flight
  exact ⟨d,f,t,q,k,⟨u,ha,wait⟩,later.path kind.plain (by simp [Plain,tcgen05,issueOf,hf]),hf,
    (CausalPo.ordinary po (by simp [tcgen05,hf]) (by simp [tcgen05,ev])).base⟩

/-- A return-row write reaches the actual pulling block through the
receiving lane, including the case of a peer alias. -/
theorem returned (hs : s < 8) (hr : r < 8)
    (ha : H.X.thOf a = some u) (owner : u.1.val = launch j 3 s ∨ u.1.val = launch j 4 s)
    (heard : Heard F (2*j+1) s r b)
    (ga : H.X.proxy a = .generic) (gb : H.X.proxy b = .generic) (ne : a ≠ b) :
    H.X.ProxyPreserved a b := by
  obtain ⟨e,g,he,⟨_,_,_,hg,recv⟩,path⟩ := heard
  obtain ⟨w,hw,_⟩ := F.answer hs hr he
  obtain ⟨d,f,_,_,_,after,leg,hf,send⟩ := U.contribution hs ha owner hw
  have next := send.trans ((F.combine_sync hs hr hw he hg recv).trans path)
  exact after.handed ga leg.to_reflTransGen hf next.to_reflTransGen gb ne

/-- The receiver's last use of a payload or count reaches all later
calls of a sender. The next bank may be cleared very early. -/
theorem reuse (hs : s < 8) (hr : r < 8)
    (ha : H.X.thOf a = some u) (owner : u.1.val%8 = s) (old : u.1.val < launch j 5 s)
    (hb : H.X.thOf b = some t) (rank : t.1.val%8 = r) (lt : launch j 5 r < t.1.val)
    (plain : H.X.Plain b) (ga : H.X.proxy a = .generic) (gb : H.X.proxy b = .generic)
    (ne : a ≠ b) : H.X.ProxyPreserved a b := by
  refine U.combined hs hr hb rank lt plain ga gb ne ?_
  intro w hw
  by_cases late : u.1.val = launch j 3 s ∨ u.1.val = launch j 4 s
  · obtain ⟨_,_,_,_,_,after,leg,_,send⟩ := U.contribution hs ha late hw
    exact after.reach (leg.trans send).to_reflTransGen
  obtain ⟨z,_,_,idx,ev⟩ := F.posts hw
  rw [Exchange.combine] at idx
  unfold launch at idx old late
  have udiv : u.1.val/8/6 = u.1.val/48 := Nat.div_div_eq_div_mul _ 8 6
  have zdiv : z.1.val/8/6 = z.1.val/48 := Nat.div_div_eq_div_mul _ 8 6
  refine ProxyPreserved.reach (H.stream_proxy ha (t := z) (by simp [thOf,ev])
    (by omega) (by omega) ?_ (by simp [Plain,tcgen05,issueOf,ev]) (proxy_own ev))
  omega

/-- Two dispatch grids on different ranks can touch the same byte when
the stride changes. Pass through the destination rank's combine. -/
theorem reuse_dispatch {q : Nat} (hs : s < 8) (hq : q < 8) (hr : r < 8)
    (ha : H.X.thOf a = some u) (idx : u.1.val = launch j 1 s)
    (published : Published F j s q a)
    (hb : H.X.thOf b = some t) (rank : t.1.val%8 = r) (lt : launch j 5 r < t.1.val)
    (plain : H.X.Plain b) (ga : H.X.proxy a = .generic) (gb : H.X.proxy b = .generic)
    (ne : a ≠ b) : H.X.ProxyPreserved a b := by
  refine U.combined hq hr hb rank lt plain ga gb ne ?_
  intro w hw
  obtain ⟨z,_,_,at_,ev⟩ := F.posts hw
  rw [Exchange.combine] at at_
  unfold launch at idx at_
  have tz : H.X.thOf w = some z := by simp [thOf,ev]
  exact (U.delivered hs hq published tz (by omega) (by unfold launch; omega)
    (by simp [Plain,tcgen05,issueOf,ev]) ga (proxy_own ev) (H.prior_ne ha tz (by omega))).reach

/-- Old combine readers finish before the next use of the return area.
They go through the next dispatch release and the writer's local start. -/
theorem reuse_return (hs : s < 8) (hr : r < 8)
    (ha : H.X.thOf a = some u) (owner : u.1.val%8 = s) (old : u.1.val/48 < j)
    (hb : H.X.thOf b = some t) (rank : t.1.val%8 = r) (lt : launch j 1 r < t.1.val)
    (plain : H.X.Plain b) (ga : H.X.proxy a = .generic) (gb : H.X.proxy b = .generic)
    (ne : a ≠ b) : H.X.ProxyPreserved a b := by
  refine U.delivered (j := j) hs hr ?_ hb rank lt plain ga gb ne
  intro w hw
  obtain ⟨f,hf⟩ := U.dispatch hw
  refine ⟨f,hf,?_⟩
  obtain ⟨_,_,_,ev,po⟩ := hf
  obtain ⟨z,_,_,idx,send⟩ := F.posts hw
  rw [Exchange.dispatch] at idx
  unfold launch at idx
  have fz : H.X.thOf f = some z := (po_thread po).trans (by simp [thOf,send])
  exact ProxyPreserved.reach (H.stream_proxy ha fz (by omega) (by omega) (.inl (by omega))
    (by simp [Plain,tcgen05,issueOf,ev]) (proxy_own ev))

end Lachesis.Dispatch.Exchange.Fences
#print axioms Lachesis.Dispatch.Exchange.Fences.returned
#print axioms Lachesis.Dispatch.Exchange.Fences.reuse
#print axioms Lachesis.Dispatch.Exchange.Fences.reuse_return
