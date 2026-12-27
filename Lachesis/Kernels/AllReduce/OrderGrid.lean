import Kernels.AllReduce.OrderStart

/-! # The launch's own grid wait

A push does all its global accesses after this wait. A norm does its final poll and stores of the control words after it. Each earlier launch of this device is either a prerequisite finished at the start or one waited for here. -/

namespace Lachesis.AllReduce.History
open Front Exec

variable {S : Launches} {C : Calls} (H : History S C)

/-- The event or its issuer is past the thread's grid wait. -/
def PastGrid (b : H.E) : Prop :=
  ∃ w t q k, H.X.ev w = .own t q k (.asyncWait .grid) ∧ H.X.Later w b

/-- Obligations of the push trace in its first block. A first invocation is fenced, and a thread that exited issued some invocation. -/
structure Released : Prop where
  exit : ∀ {t : S.Thread} {e q k}, t.1.val % 16 < 8 → t.2.1.val = 0 →
    H.X.ev e = .own t q k .exit →
    ∃ g q' k' first, H.X.ev g = .own t q' k' (.launchDependents first)
  fence : ∀ {t : S.Thread} {g q k}, t.1.val % 16 < 8 → t.2.1.val = 0 →
    H.X.ev g = .own t q k (.launchDependents true) →
    ∃ f q' k', H.X.ev f = .own t q' k' (.fence (.thread .release .gpu)) ∧
      H.PastGrid f ∧ H.X.po f g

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

theorem past_unit {i k x m n j}
    (ha : H.X.ev a = .own t (t,i) k x) (issue : H.X.issueOf b = some a)
    (lt : m < i) (hr : ownAt H.runs t m n j = some (.asyncWait .grid)) : H.PastGrid b := by
  obtain ⟨w,hw,p⟩ := H.earlier_po ha lt hr
  exact ⟨w,t,_,_,hw,.inr ⟨a,issue,p⟩⟩

theorem own_launch {q k x} (hw : H.X.ev w = .own t q k x) :
    H.X.launchAt w = t.1.val := by
  rw [← H.launch t, launchAt, cluOf, ctaOf_own hw]
  rfl

theorem own_device {q k x} (hw : H.X.ev w = .own t q k x) :
    H.X.deviceOf w = t.1.val % 8 := by
  rw [deviceOf, H.own_launch hw]
  change (S.launches[t.1.val]?).elim 0 (·.device) = _
  rw [List.getElem?_eq_getElem t.1.isLt]
  exact (H.contract.call t.1).device

private theorem thread_later (l : H.X.Later w b) : H.X.thOf w = H.X.thOf b := by
  have own {w' b' : H.E} (p : H.X.po w' b') : H.X.thOf w' = H.X.thOf b' := by
    obtain ⟨_,_,_,_,_,_,_,x,y,_⟩ := p
    simp [thOf, x, y]
  rcases l with p | ⟨i, hi, p⟩
  · exact own p
  · obtain ⟨x, hx⟩ := unitOf_some hi
    rw [own p]
    obtain ⟨_,_,_,_,_,_,_,_,y,_⟩ := p
    simp [thOf, hx, y]

theorem prior_ne (ha : H.X.thOf a = some u) (hb : H.X.thOf b = some t)
    (lt : u.1.val < t.1.val) : a ≠ b := by
  rintro rfl
  cases Option.some.inj (ha.symm.trans hb)
  exact Nat.lt_irrefl _ lt

/-- Locate the wait that covers `u`. Its event is present even if the program stalled. -/
theorem grid_wait (hb : H.X.thOf b = some t) (past : H.PastGrid b)
    (lt : u.1.val < t.1.val) (rank : u.1.val % 8 = t.1.val % 8) :
    ∃ w, H.X.WaitsFor w u ∧ H.X.Awaits w ∧ H.X.launchAt w = t.1.val ∧ H.X.Later w b := by
  obtain ⟨g, v, q, k, hg, gl⟩ := past
  have eq : v = t := by simpa [thOf, hg] using (H.thread_later gl).trans hb
  subst v
  rcases ((H.contract.call t.1).order _).mpr ⟨lt,rank⟩ with prior | flight
  · obtain ⟨w, hw, x | p⟩ := H.starts hg (by omega)
    · rw [x, hw] at hg
      cases hg
    have hs : H.X.IsStart w := ⟨_, _, _, hw⟩
    refine ⟨w, ⟨t, by simp [thOf,hw], .inl ⟨hs, H.prereq prior⟩⟩, hs.awaits, H.own_launch hw, ?_⟩
    rcases gl with e | ⟨i,hi,e⟩
    · exact .inl (H.graph.po_trans p e)
    · exact .inr ⟨i, hi, H.graph.po_trans p e⟩
  · exact ⟨g, ⟨t, by simp [thOf,hg], .inr ⟨⟨_,_,_,hg⟩, H.flight flight⟩⟩,
      ⟨_, _, _, _, hg, .inr rfl⟩, H.own_launch hg, gl⟩

/-- Every earlier thread on this device has exited. -/
theorem grid_exit (hb : H.X.thOf b = some t) (past : H.PastGrid b)
    (lt : u.1.val < t.1.val) (rank : u.1.val % 8 = t.1.val % 8) :
    ∃ q k e, H.X.ev e = .own u q k .exit := by
  obtain ⟨_, wait, _⟩ := H.grid_wait hb past lt rank
  exact H.exited wait

/-- A later store on this rank follows every earlier launch's work in execution precedence. -/
theorem grid_before (ha : H.X.thOf a = some u) (hb : H.X.thOf b = some t) (past : H.PastGrid b)
    (lt : u.1.val < t.1.val) (rank : u.1.val % 8 = t.1.val % 8)
    (effect : H.X.Effect b ∨ ∃ i, H.X.issueOf b = some i) : H.X.Before a b := by
  obtain ⟨w, wait, kind, _, l⟩ := H.grid_wait hb past lt rank
  have past : H.X.AfterGrid a w := ⟨_,ha,wait⟩
  exact past.before.trans (past.holds kind l effect)

/-- A successful poll reaches the next clear at the same address by a proxy-preserved path. The observation into the poll can be placed on the left of this path. -/
theorem grid_proxy (ha : H.X.thOf a = some u) (hb : H.X.thOf b = some t) (past : H.PastGrid b)
    (lt : u.1.val < t.1.val) (rank : u.1.val % 8 = t.1.val % 8)
    (plain : H.X.Plain b) (ga : H.X.proxy a = .generic) (gb : H.X.proxy b = .generic)
    (addr : H.X.address a = H.X.address b) : H.X.ProxyPreserved a b := by
  obtain ⟨w, wait, kind, _, l⟩ := H.grid_wait hb past lt rank
  have past : H.X.AfterGrid a w := ⟨_,ha,wait⟩
  exact (past.reach (l.path kind.plain plain).to_reflTransGen).one_proxy
    (H.prior_ne ha hb lt) (ga.trans gb.symm) (.inl ga) addr

/-- The earlier work is also made visible through different addresses within this launch. -/
theorem grid_cause (ha : H.X.thOf a = some u) (hb : H.X.thOf b = some t) (past : H.PastGrid b)
    (lt : u.1.val < t.1.val) (rank : u.1.val % 8 = t.1.val % 8)
    (plain : H.X.Plain b) (gb : H.X.proxy b = .generic)
    (atb : H.X.launchAt b = t.1.val) : H.X.Cause a b := by
  obtain ⟨w, wait, kind, hw, l⟩ := H.grid_wait hb past lt rank
  have past : H.X.AfterGrid a w := ⟨_,ha,wait⟩
  exact past.visible (l.path kind.plain plain).to_reflTransGen (hw.trans atb.symm) (by simp [gb])

end Lachesis.AllReduce.History
