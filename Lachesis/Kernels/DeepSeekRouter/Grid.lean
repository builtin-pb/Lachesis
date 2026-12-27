import Kernels.DeepSeekRouter.Exit
import Kernels.MegaMoeEightGpus.OrderCause

/-! # The grid wait delivers the packed records -/

namespace Lachesis.Router.History
open Front Exec
variable {g : Gate} {S : Launches} {A B : Launched} (H : History g S A B)
  {a b w : H.E} {u t : S.Thread}

theorem own_launch {q k x} (hw : H.X.ev w = .own t q k x) :
    H.X.launchAt w = t.1.val := by
  rw [← H.launch t, launchAt, cluOf, ctaOf_own hw]
  rfl

theorem own_device {q k x} (hw : H.X.ev w = .own t q k x) :
    H.X.deviceOf w = 0 := by
  rw [deviceOf, H.own_launch hw]
  change (S.launches[t.1.val]?).elim 0 (·.device) = _
  rw [List.getElem?_eq_getElem t.1.isLt]
  exact (H.contract.device _ (by rw [← H.launches]; exact List.getElem_mem t.1.isLt)).1

theorem flight (hu : u.1.val = 0) (ht : t.1.val = 1) : H.X.InFlight u t := by
  rw [InFlight,H.launch,H.launch]
  change u.1.val ∈ S.host.inFlight t.1.val
  simp [hu,ht,Launches.host,H.launches,H.contract.stream.2.2.2]

/-- This thread has performed a grid wait before event b. -/
def PastGrid (t : S.Thread) (b : H.E) : Prop :=
  ∃ w q k, H.X.ev w = .own t q k (.asyncWait .grid) ∧ H.X.po w b

theorem past_own {i k x m n j}
    (hb : H.X.ev b = .own t (t,i) k x) (lt : m < i)
    (hr : ownAt H.runs t m n j = some (.asyncWait .grid)) : H.PastGrid t b := by
  obtain ⟨w,hw⟩ := H.earlier hb (.inl lt) hr
  exact ⟨w,_,_,hw,H.po hw hb (.inl lt)⟩

theorem grid_wait (hu : u.1.val = 0) (ht : t.1.val = 1) (past : H.PastGrid t b) :
    ∃ w, H.X.WaitsFor w u ∧ H.X.Awaits w ∧ H.X.launchAt w = t.1.val ∧ H.X.Later w b := by
  obtain ⟨w,q,k,hw,po⟩ := past
  exact ⟨w,⟨t,by simp [thOf,hw],.inr ⟨⟨_,_,_,hw⟩,H.flight hu ht⟩⟩,
    ⟨_,_,_,_,hw,.inr rfl⟩,H.own_launch hw,.inl po⟩

theorem grid_exit (ht : t.1.val = 1) (past : H.PastGrid t b) (hu : u.1.val = 0) :
    ∃ q k e, H.X.ev e = .own u q k .exit := by
  obtain ⟨_, wait, _⟩ := H.grid_wait hu ht past
  exact H.exited wait

theorem grid_cause {q k y} (hu : u.1.val = 0) (ht : t.1.val = 1) (past : H.PastGrid t b)
    (ha : H.X.thOf a = some u) (hb : H.X.ev b = .own t q k y)
    (plain : H.X.Plain b) (gb : H.X.proxy b = .generic) : H.X.Cause a b := by
  obtain ⟨w,wait,kind,hw,l⟩ := H.grid_wait hu ht past
  have early : H.X.AfterGrid a w := ⟨_,ha,wait⟩
  exact early.visible (l.path kind.plain plain).to_reflTransGen
    (hw.trans (H.own_launch hb).symm) (by simp [gb])

end Lachesis.Router.History
#print axioms Lachesis.Router.History.grid_cause
