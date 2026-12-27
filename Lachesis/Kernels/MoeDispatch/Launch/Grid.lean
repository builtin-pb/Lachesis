import Kernels.MoeDispatch.Launch.Order

/-! # Order at griddepcontrol.wait

A dependent wait imports the work of the in-flight launches themselves.
All other earlier grids on this rank already reach the launch's start.
-/

namespace Lachesis.Dispatch.History
open Front Exec

variable {S : Launches} {C : Calls} (H : History S C)

/-- The event or its issuer is past the thread's grid wait. -/
def PastGrid (b : H.E) : Prop :=
  ∃ w t q k, H.X.ev w = .own t q k (.asyncWait .grid) ∧ H.X.Later w b

variable {a b w : H.E} {u t : S.Thread}

/-- Lift two positions in a thread's records to ordered events of the prefix. -/
theorem earlier_po {i k x m n j y}
    (hb : H.X.ev b = .own t (t,i) k x) (lt : m < i)
    (hr : ownAt H.runs t m n j = some y) :
    ∃ w, H.X.ev w = .own t (t,m) n y ∧ H.X.po w b := by
  obtain ⟨w,hw⟩ := H.earlier hb (.inl lt) hr
  exact ⟨w,hw,H.po hw hb (.inl lt)⟩

theorem past_own {i k x m n j}
    (hb : H.X.ev b = .own t (t,i) k x) (lt : m < i)
    (hr : ownAt H.runs t m n j = some (.asyncWait .grid)) : H.PastGrid b := by
  obtain ⟨w,hw,p⟩ := H.earlier_po hb lt hr
  exact ⟨w,t,_,_,hw,.inl p⟩

/-- The event at which this thread acquired an in-flight grid's work. -/
theorem grid_wait (hb : H.X.thOf b = some t) (past : H.PastGrid b)
    (flight : u.1.val ∈ S.launches[t.1].inFlight) :
    ∃ w, H.X.WaitsFor w u ∧ H.X.Awaits w ∧ H.X.launchAt w = t.1.val ∧ H.X.Later w b := by
  obtain ⟨g, v, q, k, hg, gl⟩ := past
  have eq : v = t := by simpa [thOf, hg] using (H.thread_later gl).trans hb
  subst v
  exact ⟨g, ⟨t, by simp [thOf,hg], .inr ⟨⟨_,_,_,hg⟩, H.flight flight⟩⟩,
      ⟨_, _, _, _, hg, .inr rfl⟩, H.own_launch hg, gl⟩

/-- Every earlier thread on this device has exited. -/
theorem grid_exit (hb : H.X.thOf b = some t) (past : H.PastGrid b)
    (lt : u.1.val < t.1.val) (rank : u.1.val % 8 = t.1.val % 8) :
    ∃ q k e, H.X.ev e = .own u q k .exit := by
  by_cases prev : u.1.val/48 < t.1.val/48 ∨ u.1.val/8%6 ≤ 2 ∧ t.1.val/8%6 ≠ 1
  · exact H.stream_exit hb lt rank prev
  have flight := (H.contract.inFlight t.1 u.1.val).mpr (by omega)
  obtain ⟨_, wait, _⟩ := H.grid_wait hb past flight
  exact H.exited wait

/-- A later store on this rank follows every earlier launch's work in execution precedence. -/
theorem grid_before (ha : H.X.thOf a = some u) (hb : H.X.thOf b = some t) (past : H.PastGrid b)
    (lt : u.1.val < t.1.val) (rank : u.1.val % 8 = t.1.val % 8)
    (effect : H.X.Effect b) : H.X.Before a b := by
  by_cases prev : u.1.val/48 < t.1.val/48 ∨ u.1.val/8%6 ≤ 2 ∧ t.1.val/8%6 ≠ 1
  · exact H.stream_before ha hb lt rank prev effect
  have flight := (H.contract.inFlight t.1 u.1.val).mpr (by omega)
  obtain ⟨w, wait, kind, _, l⟩ := H.grid_wait hb past flight
  have past : H.X.AfterGrid a w := ⟨_,ha,wait⟩
  exact past.before.trans (past.holds kind l (.inl effect))

/-- A successful poll reaches the next clear at the same address by a proxy-preserved path. The observation into the poll can be placed on the left of this path. -/
theorem grid_proxy (ha : H.X.thOf a = some u) (hb : H.X.thOf b = some t) (past : H.PastGrid b)
    (lt : u.1.val < t.1.val) (rank : u.1.val % 8 = t.1.val % 8)
    (plain : H.X.Plain b) (ga : H.X.proxy a = .generic) (gb : H.X.proxy b = .generic)
    (addr : H.X.address a = H.X.address b) : H.X.ProxyPreserved a b := by
  by_cases prev : u.1.val/48 < t.1.val/48 ∨ u.1.val/8%6 ≤ 2 ∧ t.1.val/8%6 ≠ 1
  · exact H.stream_proxy ha hb lt rank prev plain gb
  have flight := (H.contract.inFlight t.1 u.1.val).mpr (by omega)
  obtain ⟨w, wait, kind, _, l⟩ := H.grid_wait hb past flight
  have past : H.X.AfterGrid a w := ⟨_,ha,wait⟩
  exact (past.reach (l.path kind.plain plain).to_reflTransGen).one_proxy
    (H.prior_ne ha hb lt) (ga.trans gb.symm) (.inl ga) addr

/-- The earlier work is also made visible through different addresses within this launch. -/
theorem grid_cause (ha : H.X.thOf a = some u) (hb : H.X.thOf b = some t) (past : H.PastGrid b)
    (lt : u.1.val < t.1.val) (rank : u.1.val % 8 = t.1.val % 8)
    (plain : H.X.Plain b) (gb : H.X.proxy b = .generic)
    (atb : H.X.launchAt b = t.1.val) : H.X.Cause a b := by
  by_cases prev : u.1.val/48 < t.1.val/48 ∨ u.1.val/8%6 ≤ 2 ∧ t.1.val/8%6 ≠ 1
  · exact H.stream_cause ha hb lt rank prev plain gb
  have flight := (H.contract.inFlight t.1 u.1.val).mpr (by omega)
  obtain ⟨w, wait, kind, hw, l⟩ := H.grid_wait hb past flight
  have past : H.X.AfterGrid a w := ⟨_,ha,wait⟩
  exact past.visible (l.path kind.plain plain).to_reflTransGen (hw.trans atb.symm) (by simp [gb])

end Lachesis.Dispatch.History
