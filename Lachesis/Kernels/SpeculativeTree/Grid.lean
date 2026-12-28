import Kernels.SpeculativeTree.Exit
import Kernels.MegaMoeEightGpus.OrderCause

/-! # Start waits across calls and explicit grid waits inside each triple -/

namespace Lachesis.SpeculativeTree.History
open Front Exec
variable {S : Launches} {ds : List KDecoded} {n : Nat} {calls : Nat → Batch}
  (H : History S ds n calls) {a b w : H.E} {u t : S.Thread}

theorem own_launch {q k x} (hw : H.X.ev w = .own t q k x) :
    H.X.launchAt w = t.1.val := by
  rw [← H.launch t, launchAt, cluOf, ctaOf_own hw]
  rfl

theorem own_device {q k x} (hw : H.X.ev w = .own t q k x) :
    H.X.deviceOf w = 0 := by
  rw [deviceOf, H.own_launch hw]
  change (S.launches[t.1.val]?).elim 0 (·.device) = _
  rw [List.getElem?_eq_getElem t.1.isLt]
  exact (H.stream.at_index t.1.isLt).1

theorem flight : H.X.InFlight u t ↔ u.1.val/3 = t.1.val/3 ∧ u.1.val < t.1.val := by
  rw [InFlight, H.launch, H.launch]
  change u.1.val ∈ (S.launches[t.1.val]?).elim [] (·.inFlight) ↔ _
  rw [List.getElem?_eq_getElem t.1.isLt, Option.elim_some]
  exact H.stream.flight _

include H in
theorem entry {t : S.Thread} (ht : 0 < t.1.val) :
    (S.prog.env t).code[(S.prog.env t).start.pc]? = some (none, .asyncWait .start) := by
  obtain ⟨κ, u⟩ := t
  have ne : (S.launches[κ].prereqs.isEmpty && S.launches[κ].inFlight.isEmpty) = false := by
    by_contra! he
    have hp : 0 ∈ S.launches[κ].prereqs ∨ 0 ∈ S.launches[κ].inFlight := by
      change 0 ∈ S.launches[κ.val].prereqs ∨ 0 ∈ S.launches[κ.val].inFlight
      rw [H.stream.before κ.isLt, H.stream.flight κ.isLt]
      change 0 < κ.val at ht
      omega
    simp at he
    simp [he] at hp
  simp only [Launches.prog, ne, Bool.false_eq_true, ↓reduceIte]
  simp [startAfter, Env.start]

theorem first {t : S.Thread} {r} (ht : 0 < t.1.val) (hr : (H.runs t)[0]? = some r) :
    r = ⟨[[.asyncWait .start]], []⟩ := by
  obtain ⟨z, hz⟩ := H.issued.1 t
  cases hv : H.runs t with
  | nil => simp [hv] at hr
  | cons s rs =>
    rw [hv] at hz hr
    cases hr
    obtain ⟨b, hb, _⟩ := hz
    have v : Valid (S.prog.env t) (S.prog.env t).start ⟨[[.asyncWait .start]], []⟩ (S.prog.env t).start.adv := by
      unfold Valid
      rw [H.entry ht]
      exact ⟨⟨fun _ => .leftover, fun _ _ => .leftover, fun _ => none⟩, ⟨fun _ => 0, fun _ _ _ => none⟩, rfl⟩
    have hv := hb.resolve_right (fun h => h.noStep.2 _ _ v)
    unfold Valid at hv
    rw [H.entry ht] at hv
    obtain ⟨_, _, e⟩ := hv
    cases e
    rfl

/-- In a later launch every thread effect other than the start
has the start event before it, even in the done part of a stall. -/
theorem starts {e : H.E} {t q k x} (he : H.X.ev e = .own t q k x)
    (hn : x ≠ .asyncWait .start) (ht : 0 < t.1.val) :
    ∃ w, H.X.ev w = .own t (t, 0) 0 (.asyncWait .start) ∧ H.X.po w e := by
  obtain ⟨m, j, rfl, hm⟩ := H.own he
  have hm' := hm
  simp only [ownAt, Option.bind_eq_some_iff] at hm'
  obtain ⟨r, hr, st, hs, hj⟩ := hm'
  have pos : 0 < m := by
    by_contra! h
    obtain rfl : m = 0 := by omega
    obtain rfl := H.first ht hr
    rcases k with _ | k <;> simp at hs
    subst hs
    rcases j with _ | j <;> simp at hj
    exact hn hj.symm
  have len : 0 < (H.runs t).length := pos.trans (List.getElem?_eq_some_iff.1 hr).1
  have h0 := List.getElem?_eq_getElem len
  have ha := H.first ht h0
  have hw0 : ownAt H.runs t 0 0 0 = some (.asyncWait .start) := by simp [ownAt, h0, ha]
  obtain ⟨w, hw⟩ := H.earlier he (.inl pos) hw0
  exact ⟨w, hw, H.po hw he (.inl pos)⟩

/-- This thread has performed a grid wait before event b. -/
def PastGrid (t : S.Thread) (b : H.E) : Prop :=
  ∃ w q k, H.X.ev w = .own t q k (.asyncWait .grid) ∧ H.X.po w b

theorem past_own {i k x m n j}
    (hb : H.X.ev b = .own t (t,i) k x) (lt : m < i)
    (hr : ownAt H.runs t m n j = some (.asyncWait .grid)) : H.PastGrid t b := by
  obtain ⟨w,hw⟩ := H.earlier hb (.inl lt) hr
  exact ⟨w,_,_,hw,H.po hw hb (.inl lt)⟩

/-- A later call can rely on the implicit start. For an earlier stage in
the same call the consumer has to have passed griddepcontrol.wait. -/
theorem waits {q k y} (hu : u.1.val < t.1.val)
    (hb : H.X.ev b = .own t q k y) (hn : y ≠ .asyncWait .start)
    (past : u.1.val/3 = t.1.val/3 → H.PastGrid t b) :
    ∃ w, H.X.WaitsFor w u ∧ H.X.Awaits w ∧ H.X.launchAt w = t.1.val ∧ H.X.Later w b := by
  by_cases same : u.1.val/3 = t.1.val/3
  · obtain ⟨w,q,k,hw,po⟩ := past same
    exact ⟨w,⟨t,by simp [thOf,hw],.inr ⟨⟨_,_,_,hw⟩,H.flight.mpr ⟨same,hu⟩⟩⟩,
      ⟨_,_,_,_,hw,.inr rfl⟩,H.own_launch hw,.inl po⟩
  obtain ⟨w,hw,po⟩ := H.starts hb hn (by omega)
  refine ⟨w,⟨t,by simp [thOf,hw],.inl ⟨⟨_,_,_,hw⟩,?_⟩⟩,
    ⟨_,_,_,_,hw,.inl rfl⟩,H.own_launch hw,.inl po⟩
  show H.X.launchOf u ∈ S.host.prereqs (H.X.launchOf t)
  rw [H.launch, H.launch]
  change u.1.val ∈ (S.launches[t.1.val]?).elim [] (·.prereqs)
  rw [List.getElem?_eq_getElem t.1.isLt, Option.elim_some]
  exact (H.stream.before t.1.isLt).mpr (by omega)

theorem grid_exit {q k y} (hu : u.1.val < t.1.val)
    (hb : H.X.ev b = .own t q k y) (hn : y ≠ .asyncWait .start)
    (past : u.1.val/3 = t.1.val/3 → H.PastGrid t b) :
    ∃ q k e, H.X.ev e = .own u q k .exit := by
  obtain ⟨_,wait,_⟩ := H.waits hu hb hn past
  exact H.exited wait

theorem grid_cause {q k y} (hu : u.1.val < t.1.val) (ha : H.X.thOf a = some u)
    (hb : H.X.ev b = .own t q k (.acc y)) (past : u.1.val/3 = t.1.val/3 → H.PastGrid t b)
    (plain : H.X.Plain b) (gb : H.X.proxy b = .generic) : H.X.Cause a b := by
  obtain ⟨w,wait,kind,hw,l⟩ := H.waits hu hb (by simp) past
  have early : H.X.AfterGrid a w := ⟨_,ha,wait⟩
  exact early.visible (l.path kind.plain plain).to_reflTransGen
    (hw.trans (H.own_launch hb).symm) (by simp [gb])

end Lachesis.SpeculativeTree.History
#print axioms Lachesis.SpeculativeTree.History.grid_cause
