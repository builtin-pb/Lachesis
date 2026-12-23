import Front.Decode
import Mathlib.Data.Nat.Find

/-! # Responses of a serial cluster scheduler

The execution may stop during a request, one request can have many
destinations, and the sender can change. The only functional
dependency needed is that the response bits agree at a given index.
Every later request implies an earlier success. Completing the unseen
suffix with failure preserves every observation.
-/
namespace Lachesis.Flow.Barriers.Mailbox
open Front

structure Stream where
  payload : Nat → Nat
  extra : Nat
  more : ∀ i, (payload i).testBit clcSuccess = true ↔ i < extra

theorem Stream.recover (sent : Nat → Nat → Prop) (bound : Nat)
    (same : ∀ {i p q}, sent i p → sent i q → p = q)
    (prior : ∀ {i j v}, sent j v → i < j → ∃ w, sent i w ∧ w.testBit clcSuccess)
    (endAt : ∀ v, ¬sent bound v) :
    ∃ s : Stream, s.extra ≤ bound ∧
      (∀ i, i < s.extra → sent i (s.payload i)) ∧
      (∀ {i v}, sent i v → i ≤ s.extra ∧ s.payload i = v) := by
  classical
  let ok (i : Nat) := ∃ v, sent i v ∧ v.testBit clcSuccess = true
  have finite : ∃ i, ¬ok i := ⟨bound,fun ⟨v,h,_⟩ => endAt v h⟩
  let n := Nat.find finite
  have good : ∀ i, ok i ↔ i < n := by
    intro i
    constructor
    · rintro ⟨v,h,yes⟩
      by_contra! le
      rcases le.eq_or_lt with rfl | lt
      · exact Nat.find_spec finite ⟨v,h,yes⟩
      exact Nat.find_spec finite (prior h lt)
    · exact fun lt => not_not.mp (Nat.find_min finite lt)
  have pick (i : Nat) : ∃ w : Nat, (w.testBit clcSuccess = true ↔ ok i) ∧
      (∀ v, sent i v → w = v) := by
    by_cases h : ∃ v, sent i v
    · obtain ⟨w,hw⟩ := h
      refine ⟨w,⟨fun yes => ⟨w,hw,yes⟩,?_⟩,fun _ hv => same hw hv⟩
      rintro ⟨v,hv,yes⟩
      rwa [same hw hv]
    exact ⟨0,⟨by simp [clcSuccess],fun ⟨v,hv,_⟩ => (h ⟨_,hv⟩).elim⟩,fun v hv => (h ⟨v,hv⟩).elim⟩
  choose payload bit matchAt using pick
  refine ⟨⟨payload,n,fun i => (bit i).trans (good i)⟩,
    Nat.find_min' finite (fun ⟨v,h,_⟩ => endAt v h),?_,?_⟩
  · intro i lt
    obtain ⟨v,h,_⟩ := (good i).mpr lt
    change sent i (payload i)
    rwa [matchAt _ _ h]
  intro i v h
  exact ⟨le_of_not_gt fun lt => Nat.find_spec finite (prior h lt),matchAt _ _ h⟩

#print axioms Stream.recover
end Lachesis.Flow.Barriers.Mailbox
