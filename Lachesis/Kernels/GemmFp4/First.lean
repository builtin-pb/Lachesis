import Kernels.GemmFp4.Order
import Kernels.GemmFp4.StallTimes
import Kernels.GemmFp4.Arrival

/-! # The earliest suspended instruction -/
namespace Lachesis.GemmFp4.Stall
open Front Static
set_option maxHeartbeats 1800000
set_option maxRecDepth 30000

variable {ℓ : KLaunch} (C : Stall ℓ)

/-- At least one suspension has minimum time among the lanes. -/
structure First (t : Thread ℓ) (c : Slot) (k : Nat) : Prop extends C.Paused t c k where
  least : ∀ u d j, C.Paused u d j → ¬time u d.spot j < time t c.spot k

theorem earliest (a : ℓ.Admits text.program) (h : Contract ℓ text.program) : ∃ t c k, C.First t c k := by
  classical
  suffices ∀ p : Time, (∃ t c k, C.Paused t c k ∧ time t c.spot k = p) → ∃ t c k, C.First t c k by
    obtain ⟨t,c,k,wait⟩ := C.suspended a h
    exact this _ ⟨t,c,k,wait,rfl⟩
  intro p
  have wf : WellFounded ((· < ·) : Time → Time → Prop) := wellFounded_lt
  induction p using WellFounded.induction wf with
  | h p ih =>
    rintro ⟨t,c,k,wait,rfl⟩
    by_cases minimal : ∀ u d j, C.Paused u d j → ¬time u d.spot j < time t c.spot k
    · exact ⟨t,c,k,wait,minimal⟩
    push Not at minimal
    obtain ⟨u,d,j,w,lt⟩ := minimal
    exact ih _ lt ⟨u,d,j,w,rfl⟩

variable {C} {t u : Thread ℓ} {c d : Slot} {k m : Nat}

/-- Each lane has at least reached any earlier instruction. -/
theorem First.reached (first : C.First t c k) (a : ℓ.Admits text.program) (h : Contract ℓ text.program)
    (slot : (tape u (wins ℓ u))[m]? = some d) {j : Nat} (early : time u d.spot j < time t c.spot k) :
    m ≤ C.stop u := by
  rcases C.at_front a h u with ⟨_,eq⟩|⟨_,e,i,w⟩
  · rw [eq]; exact (List.getElem?_eq_some_iff.mp slot).1.le
  apply Nat.le_of_not_lt
  intro lt
  have less := (sorted_index (tape_sorted u _) w.here slot).1.mpr lt
  exact first.least _ _ _ w ((time_later (.inl ⟨rfl,rfl⟩) (List.mem_of_getElem? w.here)
    (List.mem_of_getElem? slot) rfl less i j).trans early)

/-- All instructions strictly earlier in a lane's path than its suspension
have returned, with the registers predicted by the symbolic execution. -/
theorem returned (C : Stall ℓ) (a : ℓ.Admits text.program) (h : Contract ℓ text.program)
    (lt : m < C.stop t) (slot : (tape t (wins ℓ t))[m]? = some c) :
    ∃ s z r, (C.runs t)[m]? = some r ∧ Valid ((ℓ.prog text.program).env t) s r z ∧
      c.At ((ℓ.prog text.program).env t) s ∧ r.fails = false ∧ s.meets = (beats ((tape t (wins ℓ t)).take m)).length ∧
      (s.pc ≤ 146 → s.clu = countAt s.pc) := by
  obtain ⟨s,run⟩ := C.run.1 t
  obtain ⟨p,_⟩ := Flow.of_run (run.take (C.stop t)).choose_spec
  have len := List.length_take_of_le (C.limit t)
  have ans := (checked_prefix a h C.run.issued C.window C.admitted t (List.take_prefix _ _) len.le p).1
  have step := slot_steps h a t (wins ℓ t) p ans
  have below := lt.trans_le len.ge
  obtain ⟨r,row,v,ok,_⟩ := (step _ below.le _ slot).2 below
  have good := fun j (hj : j < m) b hit => (step j (hj.trans below).le b hit).2 (hj.trans below)
  have path := follows h a t (wins ℓ t) p
  have at_ := path.1 _ _ slot (by simpa only [Nat.zero_add] using good)
  rw [Nat.zero_add] at at_
  rw [List.getElem?_take_of_lt lt] at row
  exact ⟨_,_,r,row,v,at_,ok,beats_count path (List.getElem?_eq_some_iff.mp slot).1.le good,(kept (List.getElem?_eq_some_iff.mp slot).1.le good).2⟩

end Lachesis.GemmFp4.Stall
#print axioms Lachesis.GemmFp4.Stall.earliest
