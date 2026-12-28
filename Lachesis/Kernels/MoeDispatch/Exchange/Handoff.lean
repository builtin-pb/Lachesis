import Kernels.MoeDispatch.Exchange.Transfer
import Kernels.MoeDispatch.Stage.Release

/-! # Reading the return area, then reusing both arrays

Return stores reach the start of combine through the staging leader.
For reuse it suffices to reach the announcement past the grid wait.
Old reads in combine reach the next producers by the dispatch exchange.
-/

namespace Lachesis.Dispatch.Exchange
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C} {F : Flags H}
    {j r s : Nat} {t u : S.Thread} {a b : H.E}

/-- The crossing of virtual addresses is at the start of the announcing
thread. Its release store reaches the acquire of the actual pulling block. -/
theorem Flags.returned (F : Flags H)
    (plansT : ∀ t : S.Thread, t.1.val/8%6 = 4 → ∃ P : H.Prefix t (fun _ => True), P.Aligned)
    (hs : s < 8) (hr : r < 8) {i k fp v}
    (ha : H.X.ev a = .own u (u,i) k (.acc ⟨fp,.write .weak v⟩))
    (owner : u.1.val = launch j 3 s ∨ u.1.val = launch j 4 s ∧ Stage.Access H u i k a)
    (heard : Heard F (2*j+1) s r b) (gb : H.X.proxy b = .generic) (ne : a ≠ b) :
    H.X.ProxyPreserved a b := by
  obtain ⟨e,g,he,⟨_,_,_,hg,recv⟩,path⟩ := heard
  obtain ⟨w,hw,_⟩ := F.answer hs hr he
  obtain ⟨z,_,_,idx,ev⟩ := F.posts hw
  rw [Exchange.combine] at idx
  obtain ⟨d,start,rfl|po⟩ := H.starts ev (by unfold launch at idx; omega)
  · cases start.symm.trans ev
  obtain ⟨f,leg,fire⟩ := Stage.before_start plansT hs idx start ha owner
  have crosses : H.X.Carries a f d := by simp only [Carries,Starts,fire,or_true]
  have send := (CausalPo.ordinary po (by simp [tcgen05,start]) (by simp [tcgen05,ev])).base
  have next := send.trans ((F.combine_sync hs hr hw he hg recv).trans path)
  exact ⟨ne,.inr ⟨f,leg,.inl (proxy_own ha),.inl ⟨gb,.inr ⟨d,.inr ⟨_,_,_,start⟩,
    .single crosses,along_of next.to_reflTransGen a⟩⟩⟩⟩

namespace Fences
variable (U : Fences F)
include U

/-- The receiver's last use of a payload or count reaches all later
calls of a sender. The next bank may be cleared very early. -/
theorem reuse (hs : s < 8) (hr : r < 8)
    (ha : H.X.thOf a = some u) (owner : u.1.val%8 = s) (old : u.1.val < launch j 5 s)
    (hb : H.X.thOf b = some t) (rank : t.1.val%8 = r) (lt : launch j 5 r < t.1.val)
    (plain : H.X.Plain b) (ga : H.X.proxy a = .generic) (gb : H.X.proxy b = .generic)
    (ne : a ≠ b) : H.X.ProxyPreserved a b := by
  refine U.combined hs hr hb rank lt plain ga gb ne ?_
  intro w hw
  obtain ⟨z,_,_,idx,ev⟩ := F.posts hw
  rw [Exchange.combine] at idx
  unfold launch at idx old
  have wz : H.X.thOf w = some z := by simp [thOf,ev]
  have plain : H.X.Plain w := by simp [Plain,tcgen05,issueOf,ev]
  by_cases prev : u.1.val/48 < z.1.val/48 ∨ u.1.val/8%6 ≤ 2 ∧ z.1.val/8%6 ≠ 1
  · exact (H.stream_proxy ha wz (by omega) (by omega) prev plain (proxy_own ev)).reach
  have flight := (H.contract.inFlight z.1 u.1.val).mpr (by omega)
  obtain ⟨d,wait,kind,_,later⟩ := H.grid_wait wz (U.combine hw) flight
  have after : H.X.AfterGrid a d := ⟨u,ha,wait⟩
  exact after.reach (later.path kind.plain plain).to_reflTransGen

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

end Fences
end Lachesis.Dispatch.Exchange
#print axioms Lachesis.Dispatch.Exchange.Flags.returned
#print axioms Lachesis.Dispatch.Exchange.Fences.reuse
#print axioms Lachesis.Dispatch.Exchange.Fences.reuse_return
