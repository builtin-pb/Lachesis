import Kernels.TopkMask.RangeEvents

/-! # A row's output pass

Both paths visit every vector exactly once in increasing order. The
input and output actions occupy adjacent slots. The only difference
in the values is the transformation applied to the original bits. -/

namespace Lachesis.TopkMask.VectorPass
open Front
variable {S : Launches} {t : S.Thread} {r j e i pc k l : Nat} {o : Replies}
  {f ld st : Nat → Nat} {xs : List (Nat × Record)} {z : Record} {x : Ev (Option Nat × Loc)}

structure Outputs (t : S.Thread) (r : Nat) (f ld st : Nat → Nat)
    (o : Replies) (xs : List (Nat × Record)) : Prop where
  size : xs.length = 2 * count t
  load : ∀ j < count t,
    xs[2*j]? = some (ld j, Action.reads (words t r j 0) (o j).1)
  store : ∀ j < count t,
    xs[2*j+1]? = some (st j, Action.writes .weak (words t r j 1)
      ((loaded (o j).1 (o j).2).map f))

theorem outputs (t : S.Thread) (r : Nat) (f ld st : Nat → Nat) (o : Replies) :
    Outputs t r f ld st o ((List.range (count t)).flatMap fun j =>
      [(ld j, Action.reads (words t r j 0) (o j).1),
       (st j, Action.writes .weak (words t r j 1) ((loaded (o j).1 (o j).2).map f))]) := by
  let acts (j : Nat) :=
    [(ld j, Action.reads (words t r j 0) (o j).1),
     (st j, Action.writes .weak (words t r j 1) ((loaded (o j).1 (o j).2).map f))]
  obtain ⟨len, atPos, _⟩ := positions acts (2 * ·) (count t) rfl
    (by intro j; simp [acts, Nat.mul_succ])
  exact ⟨len, fun j hj => atPos j hj 0 (by simp [acts]), fun j hj => atPos j hj 1 (by simp [acts])⟩

namespace Outputs
variable (h : Outputs t r f ld st o xs)
include h

theorem read (hj : j < count t) (he : e < 4) :
    ∃ z, xs[2*j]? = some (ld j, z) ∧
      (z.own[0]?).bind (·[e]?) =
        some (.acc ⟨heapWord t r j e 2, .read .weak .ret ((o j).1.own e)⟩) :=
  ⟨_, h.load j hj, read_event t r j (o j).1 he⟩

theorem write (hj : j < count t) (he : e < 4) :
    ∃ z, xs[2*j+1]? = some (st j, z) ∧
      (z.own[0]?).bind (·[e]?) =
        some (.acc ⟨heapWord t r j e 3, .write .weak (value f (o j).1 (o j).2 e)⟩) :=
  ⟨_, h.store j hj, write_event t r j (o j).1 (o j).2 f he⟩

theorem record (hit : xs[i]? = some (pc,z)) :
    ∃ j < count t,
      (i = 2*j ∧ pc = ld j ∧ z = Action.reads (words t r j 0) (o j).1) ∨
      (i = 2*j+1 ∧ pc = st j ∧ z = Action.writes .weak (words t r j 1)
        ((loaded (o j).1 (o j).2).map f)) := by
  have hi := (List.getElem?_eq_some_iff.mp hit).1
  rw [h.size] at hi
  have hj : i / 2 < count t := by omega
  refine ⟨_, hj, ?_⟩
  rcases (show i = 2 * (i/2) ∨ i = 2 * (i/2)+1 by omega) with e | e
  · rw [e] at hit
    exact .inl ⟨e, Prod.mk.inj (Option.some.inj (hit.symm.trans (h.load _ hj)))⟩
  · rw [e] at hit
    exact .inr ⟨e, Prod.mk.inj (Option.some.inj (hit.symm.trans (h.store _ hj)))⟩

theorem classify (hit : xs[i]? = some (pc,z)) (own : (z.own[k]?).bind (·[l]?) = some x) :
    ∃ j < count t, k = 0 ∧ l < 4 ∧
      ((i = 2*j ∧ pc = ld j ∧
        x = .acc ⟨heapWord t r j l 2, .read .weak .ret ((o j).1.own l)⟩) ∨
       (i = 2*j+1 ∧ pc = st j ∧
        x = .acc ⟨heapWord t r j l 3, .write .weak (value f (o j).1 (o j).2 l)⟩)) := by
  obtain ⟨j, hj, ⟨hi, hp, rfl⟩ | ⟨hi, hp, rfl⟩⟩ := h.record hit
  · obtain ⟨hk, hl, eq⟩ := read_only own
    exact ⟨j, hj, hk, hl, .inl ⟨hi, hp, eq⟩⟩
  · obtain ⟨hk, hl, eq⟩ := write_only own
    exact ⟨j, hj, hk, hl, .inr ⟨hi, hp, eq⟩⟩

end Outputs
end Lachesis.TopkMask.VectorPass
#print axioms Lachesis.TopkMask.VectorPass.Outputs.classify
