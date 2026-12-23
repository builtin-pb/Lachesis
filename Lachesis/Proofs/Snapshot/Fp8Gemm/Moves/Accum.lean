import Proofs.Snapshot.Fp8Gemm.Accum.Rings
import Proofs.Snapshot.Fp8Gemm.Moves.Fill

/-! # What the waits of the accumulator ring and the teardown lack

An output lane stopped at the wait for its accumulator lacks the commit of that visit or of an earlier one on the same
accumulator; a leading MMA lane stopped before a visit, or after the last, lacks an output lane's return in an earlier
visit; an MMA lane stopped at the teardown lacks a lane of the other CTA. -/
namespace Lachesis.Gemm.Moves
open Front Project Flow Scheduler Reader Iterations Inputs
open Accum (committer posted)

/-- The accumulator of a visit. -/
def cell (i : Nat) : Fin 4 := ⟨Accum.slot i,Accum.slot_lt i⟩

/-- A lane of the output warps. -/
def Writes (x : Actor) : Prop := 4 ≤ x.1.2.val

/-- The CTA that pairs with rank `r`'s. -/
def across (r : Fin 4) : Fin 4 := ⟨r.val/2*2+(r.val+1)%2,by omega⟩

variable {ℓ : KLaunch} {a b c : Nat} {h : Host ℓ program a b c} {C : Stall (ℓ.prog program)} {v : View h C.runs C.H}
  {u : Fin ℓ.nctas} (f : Halt v u) {win : Nat → Nat → Fin 32} {x : Actor} {p : Fin 2} {l : Fin 32} {i j k n : Nat}
  (acc : Accum.Team v u win)
local notation "T" => place h u

theorem _root_.Lachesis.Gemm.Cells.Event.at_ {t : Thread ℓ} {q : Nat} (e : Cells.Event v t q i k) : v.At t q i k :=
  ⟨e.visit,e.live.le,e.line⟩

set_option maxRecDepth 64000 in
theorem calm : Trace.meeting program.body 887 = false := by by_reduction

theorem writer_role {x : Actor} (w : Writes x) : View.assigned (T x) .output := Accum.role_output w

theorem turn_cell (i : Nat) : Accum.turn (cell i) (i/4) = i := Accum.unturn i

/-- An earlier visit on the same accumulator, or this one. -/
theorem turn_back {m : Nat} (le : m ≤ i/4) : Accum.turn (cell i) m ≤ i ∧ Accum.turn (cell i) m%4 = i%4 ∧
    (m < i/4 → Accum.turn (cell i) m < i) := by
  simp only [Accum.turn,cell,Accum.slot]; omega

theorem record_of {e : {e // C.D e}} {n : Name (Thread ℓ) Loc} {s : Thread ℓ × Nat} (pos : v.name e = n) (at_ : n.record = some s) :
    (v.name e).record = some s := by rw [pos,at_]

include acc

theorem commit_owed (wx : Writes x) (at_ : Cells.Event v (T x) 1401 i k) (wait : C.Waiting (T x) k)
    (aligned : v.name = C.label) :
    ∃ i' ≤ i, ∀ j e, Cells.Event v (T (committer u win (Inputs.group x.1.1))) 1013 i' j →
      v.name e ≠ .unit (T (committer u win (Inputs.group x.1.1))) j (x.1.1.val%2) 0 := by
  have role := writer_role (h := h) (u := u) wx
  have row : Query (C.runs (T x)) k ((Accum.account acc).location (.full x.1.1 (cell i))) ((i/4+1)%2 == 0) :=
    (Accum.full_poll role at_.at_).query
  obtain ⟨m,lt,z,due,no⟩ := C.owed (Accum.projects acc) (w := .full x.1.1 (cell i)) rfl (Accum.account acc).object_at wait row fun no =>
    (Accum.matched acc).reserve (i := committer u win (Inputs.group x.1.1)) (Finset.mem_singleton_self _)
      (fun _ post => .via (Accum.full_after acc post) (i := x) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,wx⟩)
        fun _ prior => Accum.empty_after acc prior) fun ⟨q,k',again,stamp⟩ => no ⟨q,by
          rw [turn_cell] at again
          obtain rfl := again.unique (d := .output) Accum.once.2.2.1 role at_.at_
          exact aligned ▸ stamp⟩
  refine ⟨_,(turn_back (show m ≤ i/4 by omega)).1,fun j e ev pos => no ⟨e,due,?_⟩⟩
  obtain rfl := Finset.mem_singleton.mp due
  exact .full ev.at_ rfl pos

/-- The part common to the wait before a visit and to the four after the last: an unpaid return of an earlier visit. -/
theorem return_owed {t : Thread ℓ} (wait : C.Waiting t k)
    (row : Query (C.runs t) k ((Accum.account acc).location (.empty p (cell i))) (i/4%2 == 0))
    (apart : ∀ x j e, Writes x → Inputs.group x.1.1 = p → v.At (T x) 1740 i j → v.name e = .own (T x) j 0 0 →
      (Accum.ledger v u win).Post (.empty p (cell i)) (i/4) x e → False) :
    ∃ i' < i, i'%4 = i%4 ∧ ∃ x, Writes x ∧ Inputs.group x.1.1 = p ∧
      ∀ j e, Cells.Event v (T x) 1740 i' j → v.name e ≠ .own (T x) j 0 0 := by
  obtain ⟨m,lt,z,due,no⟩ := C.owed (Accum.projects acc) (w := .empty p (cell i)) rfl (Accum.account acc).object_at wait row (fun _ => by
    have side : Inputs.group (lead p) = p := (by decide : ∀ p, Inputs.group (lead p) = p) p
    refine ⟨((lead p,4),0),Finset.mem_filter.mpr ⟨Finset.mem_univ _,side,le_rfl⟩,?_⟩
    rintro ⟨e,post⟩
    have key := post.2
    cases key with
    | empty at_ high pos =>
    rw [turn_cell] at at_
    exact apart _ _ _ high side at_ pos post)
  obtain ⟨_,pair,high⟩ := Finset.mem_filter.mp due
  exact ⟨_,(turn_back lt.le).2.2 lt,(turn_back lt.le).2.1,z,high,pair,fun j e ev pos => no ⟨e,due,.empty ev.at_ high pos⟩⟩

include f in
theorem empty_wait_owed (at_ : Cells.Event v (T (leader p l)) 887 i k) (wait : C.Waiting (T (leader p l)) k)
    (apart : ∀ l' j, Cells.Event v (T (leader p l')) 1013 i j → C.clock (T (leader p l)) k < C.clock (T (leader p l')) j) :
    ∃ i' < i, i'%4 = i%4 ∧ ∃ x, Writes x ∧ Inputs.group x.1.1 = p ∧
      ∀ j e, Cells.Event v (T x) 1740 i' j → v.name e ≠ .own (T x) j 0 0 := by
  have work := (Accum.worker acc (x := leader p l) (p := p) rfl).1
  refine return_owed acc wait (Accum.empty_poll work at_.at_).query fun x j e wx pair ev pos post => ?_
  have role := writer_role (h := h) (u := u) wx
  have rec_ := record_of pos rfl
  obtain ⟨j',lt,first⟩ := ev.earlier (Accum.crosses_wait role ev.bound) (by decide)
  obtain ⟨q,atQ,_⟩ := v.index.wait_before (posted acc post rec_) (v.index.record rec_) lt (Accum.full_poll role first).query
  obtain ⟨le,all⟩ := (Accum.matched acc).acquired (.full (s := cell i) (n := i/4) rfl wx (by rwa [turn_cell]) atQ)
  obtain ⟨e',post',_⟩ := all (i/4) (by omega) _ (Finset.mem_singleton_self _)
  have key := post'.2
  cases key with
  | full there zero pos' =>
  rw [turn_cell] at there
  rw [pair] at there pos'
  have live := v.index.record (record_of pos' rfl)
  have := crossed f (t := T (leader p l)) (y := T (committer u win p)) rfl
    ((leader_role p l).mma_warp.trans (leader_role p (win (ℓ.clusters.cta u (lead p)) 0)).mma_warp.symm)
    (v.index.heldUnit (v.run _) pos') live wait (by rw [at_.line]; exact calm)
  have := apart _ _ ⟨there.toWithin,live,there.pc⟩
  exact absurd this (not_lt.mpr ‹_›)

/-- A wait after the last visit asks for a visit nobody has. -/
theorem drain_owed (n : Fin 4) (start : v.entry (T (leader p l)) ≤ k) (live : k ≤ (C.runs (T (leader p l))).length)
    (pc : ((v.run (T (leader p l))).st k).pc = Cells.tail n) (wait : C.Waiting (T (leader p l)) k)
    (none : ∀ x, Writes x → (v.book (T x)).last < (v.book (T (leader p l))).last+1+n) :
    ∃ i' < (v.book (T (leader p l))).last+1+n, i'%4 = ((v.book (T (leader p l))).last+1+n)%4 ∧ ∃ x, Writes x ∧ Inputs.group x.1.1 = p ∧
        ∀ j e, Cells.Event v (T x) 1740 i' j → v.name e ≠ .own (T x) j 0 0 :=
  return_owed acc wait (Accum.tail_poll (Accum.worker acc (x := leader p l) (p := p) rfl).1 start live pc).2.query
    fun x _ _ wx _ ev _ _ => (none x wx).not_ge ev.bound

omit acc in
theorem mate_across : ∀ r : Fin 4, Accum.mate r = across r := by decide

theorem close_owed {r : Fin 4} (live : k ≤ (C.runs (T ((r,0),l))).length) (pc : ((v.run (T ((r,0),l))).st k).pc = 1071)
    (wait : C.Waiting (T ((r,0),l)) k) :
    ∃ l', ∀ j e, j < (C.runs (T ((across r,0),l'))).length →
      ((v.run (T ((across r,0),l'))).st j).pc = Accum.payAt (across r) → v.name e ≠ .own (T ((across r,0),l')) j 0 0 := by
  have row : Query (C.runs (T ((r,0),l))) k ((Accum.account acc).location (.close r)) (1%2 == 0) := (Accum.close_poll live pc).query
  obtain ⟨m,lt,z,due,no⟩ := C.owed (Accum.projects acc) (w := .close r) rfl (Accum.account acc).object_at wait row (fun _ => by
      refine ⟨((Accum.mate r,0),0),Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩,?_⟩
      rintro ⟨_,_,key⟩
      cases key)
  obtain rfl : m = 0 := by omega
  have side := (Finset.mem_filter.mp due).2
  rw [mate_across] at side
  obtain ⟨z,l'⟩ := z
  obtain rfl : z = _ := side
  exact ⟨l',fun j e lt pc pos => no ⟨e,due,.close lt.le pc pos⟩⟩

end Lachesis.Gemm.Moves
