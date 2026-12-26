import Kernels.TopkMask.RangeTransfer
import Kernels.TopkMask.Tape

/-! # The events inside each vector action

Each access has a separate event for each element. Its column counts
words, while the executed byte locations count from the allocation
base. The arithmetic below also locates each event by its position in
the list, before that list is embedded into an executed thread. -/

namespace Lachesis.TopkMask.VectorPass
open Front

variable {S : Launches} {t : S.Thread} {r j e i pc k l : Nat}
  {o : Replies} {y : Told} {p : Pick} {x : Ev (Option Nat × Loc)}

def col (t : S.Thread) (j e : Nat) :=
  t.2.1.val % 3 * chunk S.launches[t.1].ℓ + cursor 4 t.2.2.val j + e

def heapWord (t : S.Thread) (r j e a : Nat) : List (Option Nat × Loc) :=
  (List.range 4).map fun b =>
    (some t.1.val, .heap a (offset S.launches[t.1].ℓ r (col t j e) + b))

theorem col_bound (H : History S) (hj : j < count t) (he : e < 4) :
    col t j e < vocab S.launches[t.1].ℓ := by
  obtain ⟨_, hc⟩ := H.call t.1
  have := (hc.visit_fits (.inr rfl) (Nat.mod_lt t.2.1.val (by decide)) (H.tid t) hj).2
  unfold col
  omega

theorem one_stage {es : List (Ev (Option Nat × Loc))}
    (own : ([es][k]?).bind (·[l]?) = some x) : k = 0 ∧ l < es.length := by
  cases k with
  | zero =>
    have h : es[l]? = some x := own
    exact ⟨rfl, (List.getElem?_eq_some_iff.mp h).1⟩
  | succ k => simp at own

theorem read_event (t : S.Thread) (r j : Nat) (y : Told) (he : e < 4) :
    ((Action.reads (words t r j 0) y).own[0]?).bind (·[e]?) =
      some (.acc ⟨heapWord t r j e 2, .read .weak .ret (y.own e)⟩) := by
  unfold heapWord col
  rw [← element t r j e]
  interval_cases e <;> rfl

theorem read_only
    (own : ((Action.reads (words t r j 0) y).own[k]?).bind (·[l]?) = some x) :
    k = 0 ∧ l < 4 ∧ x = .acc ⟨heapWord t r j l 2, .read .weak .ret (y.own l)⟩ := by
  obtain ⟨rfl, hl⟩ := one_stage own
  exact ⟨rfl, hl, Option.some.inj (own.symm.trans (read_event t r j y hl))⟩

def value (f : Nat → Nat) (y : Told) (p : Pick) (e : Nat) :=
  f ((y.own e).loaded 4 (p.num e)) % 2^32

theorem write_event (t : S.Thread) (r j : Nat) (y : Told) (p : Pick) (f : Nat → Nat)
    (he : e < 4) :
    ((Action.writes .weak (words t r j 1) ((loaded y p).map f)).own[0]?).bind (·[e]?) =
      some (.acc ⟨heapWord t r j e 3, .write .weak (value f y p e)⟩) := by
  unfold heapWord col
  rw [← element t r j e]
  interval_cases e <;> rfl

theorem write_only {f : Nat → Nat}
    (own : ((Action.writes .weak (words t r j 1) ((loaded y p).map f)).own[k]?).bind
      (·[l]?) = some x) :
    k = 0 ∧ l < 4 ∧ x = .acc ⟨heapWord t r j l 3, .write .weak (value f y p l)⟩ := by
  obtain ⟨rfl, hl⟩ := one_stage own
  exact ⟨rfl, hl, Option.some.inj (own.symm.trans (write_event t r j y p f hl))⟩

theorem split (t : S.Thread) (r : Nat) (site : Nat → Nat)
    (writes : Nat → Told → Pick → List (Nat × Record)) (tail : Route) (m : Nat) (o : Replies) :
    suffix t r site writes tail 0 m o = suffix t r site writes Script.finish 0 m o ++
      tail m (fun j => o (j + count t)) := by
  rw [records, records]
  simp only [Script.finish, List.append_nil]

end Lachesis.TopkMask.VectorPass
#print axioms Lachesis.TopkMask.VectorPass.read_only
#print axioms Lachesis.TopkMask.VectorPass.write_only

namespace Lachesis.TopkMask
open Front

/-- All earlier actions in this piece occur before instruction n.
This holds even when the admitted events stop at a stalled barrier. -/
def History.Earlier {S : Launches} (H : History S) (t : S.Thread) (n : Nat)
    (xs : Actions) (i : Nat) : Prop :=
  ∀ {j pc z}, j < i → xs[j]? = some (pc,z) → ∃ q < n, (H.runs t)[q]? = some z

end Lachesis.TopkMask
