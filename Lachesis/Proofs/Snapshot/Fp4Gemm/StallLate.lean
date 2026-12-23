import Proofs.Snapshot.Fp4Gemm.StallTimes
import Proofs.Snapshot.Fp4Gemm.LedgerTraffic

/-! # What a thread owes while it is stopped

An event of a place that is not done keeps its thread at that place or before it (`late`). For the payments of the mbarriers
that reads: a payment not made is owed by a thread stopped at its place or before (`owes`). -/
namespace Lachesis.Fp4
open Front Static Project Warp Protocol
open Flow (Term Valuation State Took)

variable {ℓ : KLaunch} {C : Stall (ℓ.prog program)} {v : View ℓ C.runs C.H} {live : Thread ℓ → Nat} {wins : Thread ℓ → Bool}
  {t s : Thread ℓ} {i j k m u : Nat} {r : StepOut Loc} {c : Slot} {p : Spot}

/-- The threads' tapes. -/
noncomputable abbrev tapes (wins : Thread ℓ → Bool) (t : Thread ℓ) : List Slot := tape t (wins t)

/-- A line has one payment, but for a commit's two units. -/
theorem Ref.fits.first {q : Nat} {f : Ref} (a : f.fits q) (b : Ref.fits q (.own 0 0)) : f = .own 0 0 := by
  unfold Ref.fits at a b; split_ifs at a b <;> simp_all
theorem Ref.fits.second {q i : Nat} {f : Ref} (a : f.fits q) (b : Ref.fits q (.unit i 0)) : ∃ j, f = .unit j 0 := by
  rcases f with _ | ⟨_,_ | _⟩ <;> unfold Ref.fits at a b <;> split_ifs at a b <;> simp_all
theorem Ref.fits.third {q : Nat} {f : Ref} (a : f.fits q) (b : Ref.fits q (.unit 0 2)) : f = .unit 0 2 := by
  unfold Ref.fits at a b; split_ifs at a b <;> simp_all
theorem Pays.twin {w : Word} {n : Nat} {q : Seat} {f : Ref} (pay : Pays ℓ w n q t p f) (unit : ∃ j, f = .unit j 0) : ∃ j < 2, f = .unit j 0 := by
  obtain ⟨j,rfl⟩ := unit
  refine ⟨j,?_,rfl⟩
  cases w <;> simp [Pays] at pay
  · split at pay <;> simp at pay
  all_goals omega

namespace Halt
variable (H : Halt C v live wins) (T : Tale v live wins)
include H T

/-- A waiting thread stands at a slot with a call, and its record is what the table's call leaves. -/
theorem here (wait : C.Waiting t (live t)) : ∃ c r, (tape t (wins t))[live t]? = some c ∧ c.op.isSome ∧ (C.runs t)[live t]? = some r ∧ Blocks r ∧
    ((v.run t).st (live t)).pc = c.spot.pc ∧
      Took ((ℓ.prog program).env t) ((v.run t).st (live t)) (callAt t c.spot (data ((v.run t).st (live t)))) r ((v.run t).st (live t+1)) :=
  H.slot wait (T.prior le_rfl)

/-- A thread waits at the record where it stopped, at a stage of it. -/
theorem stopped (lt : live t < (tape t (wins t)).length) : ∃ k, C.At t (live t) k := by
  obtain ⟨b,k,j,h⟩ := H.stands lt (T.prior le_rfl)
  exact ⟨k,b,j,h⟩

/-- A thread that has not come to a place is stopped before it. -/
theorem far (hc : (tape t (wins t))[m]? = some c) (gt : live t < m) (k : Nat) : C.Behind (tapes wins) t c.spot k := by
  have inside := (List.getElem?_eq_some_iff.mp hc).1
  obtain ⟨q,wait⟩ := H.stopped T (t := t) (by omega)
  have hl := List.getElem?_eq_getElem (l := tape t (wins t)) (i := live t) (by omega)
  exact ⟨_,q,_,wait,hl,.inl ((sorted_index (tape_sorted t (wins t)) hl hc).1.mpr gt)⟩

/-- **An event that is not done keeps its thread at its stage of its place, or before.** -/
theorem late (hc : (tape t (wins t))[m]? = some c)
    (does : m ≤ live t → ∀ r, (C.runs t)[m]? = some r → ((v.run t).st (m+1)).fault = false → ∃ x, (r.own[k]?).bind (·[j]?) = some x)
    (fine : m = live t → ∀ r, (C.runs t)[m]? = some r → Blocks r → ((v.run t).st (m+1)).fault = false)
    (no : m ≤ live t → ¬∃ e, v.name e = .own t m k j) : C.Behind (tapes wins) t c.spot k := by
  have inside := (List.getElem?_eq_some_iff.mp hc).1
  rcases Nat.lt_trichotomy m (live t) with lt | rfl | gt
  · exfalso
    have row := List.getElem?_eq_getElem (lt.trans_le (T.reach.le t))
    obtain ⟨x,hx⟩ := does lt.le _ row (T.clean lt)
    exact no lt.le (H.event lt (by rw [ownAt,row]; exact hx))
  · obtain ⟨q,wait⟩ := H.stopped T inside
    refine ⟨_,q,c,wait,hc,.inr ⟨rfl,?_⟩⟩
    by_contra! past
    have row := List.getElem?_eq_getElem (C.record wait.waiting)
    obtain ⟨x,hx⟩ := does le_rfl _ row (fine rfl _ row (C.blocks wait.waiting row))
    obtain ⟨e,he⟩ := wait.done (.inr ⟨rfl,past⟩) (show ownAt C.runs t (live t) k j = some x by rw [ownAt,row]; exact hx)
    exact no le_rfl ⟨e,by rw [H.named]; exact he⟩
  · exact H.far T hc gt k

/-- At a place without a meeting nothing fails. -/
theorem calm (hc : (tape t (wins t))[m]? = some c) (le : m ≤ live t) (quiet : c.meets = false) {r : StepOut Loc} (row : (C.runs t)[m]? = some r) :
    ((v.run t).st (m+1)).fault = false := (T.at_ le hc).calm (H.valid row) quiet

omit H in
theorem call_mask (hc : c ∈ tape t (wins t)) (op : c.op.isSome) (s : State) : (callAt t c.spot (data s)).mask.isSome = c.meets :=
  Slot.call_meets ((tape_call T.reckoned T.host hc).resolve_left (by rintro no; simp [no] at op) s)

/-- The own event by which a payment is made, or issued. -/
def _root_.Lachesis.Fp4.Ref.issue : Ref → Nat | .own _ j => j | .unit j _ => j

/-- **Who has not paid is stopped at the payment's place or before it.** -/
theorem owes {w : Word} {n : Nat} {q : Seat} {f : Ref} (due : q ∈ due w) (pay : Pays ℓ w n q t p f)
    (made : Made t (wins t) p) (no : ¬∃ e, Happens v live wins t p f e) :
    C.Behind (tapes wins) t p 0 := by
  obtain ⟨c,mem,op,rfl⟩ := made
  obtain ⟨m,hc⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨line,fits,_⟩ := pay.line due
  have G := fun x => gives (x := x) H.host ⟨c,mem,op,rfl⟩ line
  have quiet : c.meets = false := by
    rw [← call_mask T mem op ((v.run t).st m)]
    have := G (data ((v.run t).st m))
    generalize callAt t c.spot (data ((v.run t).st m)) = i at this
    cases this <;> rfl
  /- The payment is the record's first own event, or a unit that event starts. -/
  have does (le : m ≤ live t) (r : StepOut Loc) (row : (C.runs t)[m]? = some r) : (∃ x, (r.own[0]?).bind (·[f.issue]?) = some x) ∧
      (f = .own 0 0 ∨ ∃ i l y, f = .unit i l ∧ (r.unit[i]?).bind (·[l]?) = some y) := by
    have run := T.took le row hc op
    have g := G (data ((v.run t).st m))
    generalize callAt t c.spot (data ((v.run t).st m)) = i at g run
    cases g with
    | arrive real due' names pay' _ =>
      have b := Word.bounds real
      obtain ⟨_,_,rfl,_⟩ := Shape.arrive (H.host.mbar names (by omega) b.1) run
      obtain rfl := fits.first (pay'.line due').2.1
      exact ⟨⟨_,rfl⟩,.inl rfl⟩
    | commit all =>
      obtain ⟨w₀,_,_,real,due',_,rfl,pay',_⟩ := all 0 (by decide)
      have b := Word.bounds real
      obtain ⟨ws,len,rfl,_⟩ := Shape.commit (mask := some 3) (H.host.both (rank_lt t) (by omega))
        (by simp [H.host.mbar (.pair 0 (by decide)) (show w₀.off + 8 ≤ 228352 by omega) b.1,H.host.mbar (.pair 1 (by decide)) (show w₀.off + 8 ≤ 228352 by omega) b.1]; rfl) run
      obtain ⟨i,two,rfl⟩ := pay.twin (fits.second (pay'.line due').2.1)
      obtain ⟨x,y,rfl⟩ := List.length_eq_two.mp len
      interval_cases i <;> exact ⟨⟨_,rfl⟩,.inr ⟨_,_,_,rfl,rfl⟩⟩
    | load hi real pay' brings into placed box =>
      obtain ⟨_,_,_,_,_,rfl,_⟩ := H.host.laid hi into placed box run
      obtain rfl := fits.third (pay'.line (brings_due (rank_lt t) brings).1).2.1
      exact ⟨⟨_,rfl⟩,.inr ⟨0,2,_,rfl,rfl⟩⟩
  refine H.late T (j := f.issue) hc (fun le r row _ => (does le r row).1) (fun e r row _ => H.calm T hc e.le quiet row) fun le ⟨e,he⟩ => no ?_
  have row := List.getElem?_eq_getElem (v.index.record (e := e) (t := t) (i := m) (by rw [he]; rfl))
  rcases (does le _ row).2 with rfl | ⟨i,l,y,rfl,hy⟩
  · exact ⟨e,m,c,le,hc,op,rfl,he⟩
  · obtain ⟨a,ha⟩ := v.units he row hy
    exact ⟨a,m,c,le,hc,op,rfl,ha⟩

end Halt
end Lachesis.Fp4
