import Kernels.TopkMask.RangeEvents
import Kernels.TopkMask.RangeStageWord

/-! # The load and store positions of every staged key

There are two records for a singleton vector and five for each
vector inside the loop. All four key events occur in the same
stage of the singleton store, or in consecutive scalar stores. -/

namespace Lachesis.TopkMask.Stage
open Front VectorPass
variable {S : Launches} {t : S.Thread} {r j e i pc m k l a : Nat} {o : Replies}
  {y : Told} {p : Pick} {z : Record} {x : Ev (Option Nat × Loc)}

theorem split (t : S.Thread) (r : Nat) (tail : Route) (m : Nat) (o : Replies) :
    script t r tail m o = script t r Script.finish m o ++ tail m (fun j => o (j + count t)) :=
  VectorPass.split t r _ (writes t) tail m o

def readAt (t : S.Thread) (j : Nat) := 5*j - 3*min j (count t % 2)
def writeAt (t : S.Thread) (j e : Nat) := readAt t j + 1 + if j < count t % 2 then 0 else e
def slot (t : S.Thread) (j e : Nat) := if j < count t % 2 then e else 0

theorem ordered (he : e < 4) :
    readAt t j < writeAt t j e ∧ writeAt t j e < readAt t (j+1) := by
  unfold writeAt readAt
  split <;> omega

private def block (t : S.Thread) (r : Nat) (o : Replies) (j : Nat) : List (Nat × Record) :=
  (tag 207 228 248 (count t) j, Action.reads (words t r j 0) (o j).1) ::
    writes t j (o j).1 (o j).2

private theorem blocks (t : S.Thread) (r m : Nat) (o : Replies) :
    script t r Script.finish m o = (List.range (count t)).flatMap (block t r o) := by
  rw [records]
  simp only [Script.finish, List.append_nil]
  rfl

private theorem next (t : S.Thread) (r : Nat) (o : Replies) (j : Nat) :
    readAt t (j+1) = readAt t j + (block t r o j).length := by
  unfold readAt block writes
  split <;> simp only [List.length_cons, List.length_nil, scalars, List.length_map,
    List.length_range] <;> omega

private theorem at_block (hj : j < count t) (ha : a < (block t r o j).length) :
    (script t r Script.finish m o)[readAt t j + a]? = (block t r o j)[a]? := by
  rw [blocks]
  exact (positions (block t r o) (readAt t) _ (by simp [readAt]) (next t r o)).2.1 _ hj _ ha

theorem read (t : S.Thread) (r m : Nat) (o : Replies) (hj : j < count t) (he : e < 4) :
    ∃ z, (script t r Script.finish m o)[readAt t j]? =
        some (tag 207 228 248 (count t) j, z) ∧
      (z.own[0]?).bind (·[e]?) =
        some (.acc ⟨heapWord t r j e 2, .read .weak .ret ((o j).1.own e)⟩) :=
  ⟨_, at_block (r := r) (m := m) (o := o) (a := 0) hj (by simp [block]), read_event t r j (o j).1 he⟩

private theorem shared_event (t : S.Thread) (j : Nat) (y : Told) (p : Pick) (he : e < 4) :
    ((Action.writes .weak ((List.range 4).map (word t j)) ((loaded y p).map make)).own[0]?).bind
      (·[e]?) = some (.acc ⟨word t j e, .write .weak (value make y p e)⟩) := by
  interval_cases e <;> rfl

theorem write (t : S.Thread) (r m : Nat) (o : Replies) (hj : j < count t) (he : e < 4) :
    ∃ z, (script t r Script.finish m o)[writeAt t j e]? =
        some (tag 220 (235 + 4*e) (252 + 4*e) (count t) j, z) ∧
      (z.own[0]?).bind (·[slot t j e]?) =
        some (.acc ⟨word t j e, .write .weak (value make (o j).1 (o j).2 e)⟩) := by
  unfold writeAt slot tag
  by_cases h : j < count t % 2
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h, Nat.add_zero,
      at_block (a := 1) hj (by simp [block,writes,h])]
    simp only [block, writes, h, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero]
    exact ⟨_, rfl, shared_event t j (o j).1 (o j).2 he⟩
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, Nat.add_assoc, Nat.add_comm 1 e,
      at_block (a := e+1) hj (by simp [block,writes,h,scalars]; omega)]
    simp only [block, writes, h, ↓reduceIte, scalars, List.getElem?_cons_succ,
      List.getElem?_map, List.getElem?_range he, Option.map_some]
    split <;> exact ⟨_, rfl, rfl⟩

private theorem at_record (hit : (script t r Script.finish m o)[i]? = some (pc,z)) :
    ∃ j < count t,
      (i = readAt t j ∧ pc = tag 207 228 248 (count t) j ∧
        z = Action.reads (words t r j 0) (o j).1) ∨
      (∃ a, i = readAt t j + 1 + a ∧ (writes t j (o j).1 (o j).2)[a]? = some (pc,z)) := by
  rw [blocks] at hit
  obtain ⟨_, get, cover⟩ := positions (block t r o) (readAt t) (count t)
    (by simp [readAt]) (next t r o)
  obtain ⟨j, hj, a, ha, rfl⟩ := cover _ (List.getElem?_eq_some_iff.mp hit).1
  rw [get j hj a ha] at hit
  refine ⟨_, hj, ?_⟩
  cases a with
  | zero =>
    have eq : (tag 207 228 248 (count t) j, Action.reads (words t r j 0) (o j).1) = (pc,z) :=
      Option.some.inj hit
    exact .inl ⟨rfl, Prod.mk.inj eq.symm⟩
  | succ a => exact .inr ⟨a, by omega, hit⟩

private theorem from_write
    (hit : (writes t j y p)[a]? = some (pc,z))
    (own : (z.own[k]?).bind (·[l]?) = some x) :
    k = 0 ∧ ∃ e < 4, l = slot t j e ∧ readAt t j + 1 + a = writeAt t j e ∧
      pc = tag 220 (235 + 4*e) (252 + 4*e) (count t) j ∧
      x = .acc ⟨word t j e, .write .weak (value make y p e)⟩ := by
  unfold writes at hit
  split at hit
  next h =>
    have ha : a < 1 := (List.getElem?_eq_some_iff.mp hit).1
    obtain rfl : a = 0 := by omega
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hit
    obtain ⟨rfl, rfl⟩ := hit
    obtain ⟨rfl, hl⟩ := one_stage own
    have hl' : l < 4 := hl
    exact ⟨rfl, l, hl', (ite_eq_left h).symm, by simp [writeAt,h], (ite_eq_left h).symm,
      Option.some.inj (own.symm.trans (shared_event t j y p hl'))⟩
  next h =>
    have ha : a < 4 := by simpa [scalars] using (List.getElem?_eq_some_iff.mp hit).1
    simp only [scalars, List.getElem?_map, List.getElem?_range ha, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at hit
    obtain ⟨rfl, rfl⟩ := hit
    obtain ⟨rfl, hl⟩ := one_stage own
    have hl' : l < 1 := hl
    obtain rfl : l = 0 := by omega
    refine ⟨rfl, a, ha, (ite_eq_right h).symm, by simp [writeAt,h], ?_, Option.some.inj own.symm⟩
    simp only [tag, ite_eq_right h]
    split <;> rfl

theorem classify (hit : (script t r Script.finish m o)[i]? = some (pc,z))
    (own : (z.own[k]?).bind (·[l]?) = some x) :
    ∃ j < count t, k = 0 ∧
      ((l < 4 ∧ i = readAt t j ∧ pc = tag 207 228 248 (count t) j ∧
        x = .acc ⟨heapWord t r j l 2, .read .weak .ret ((o j).1.own l)⟩) ∨
       (∃ e < 4, l = slot t j e ∧ i = writeAt t j e ∧
        pc = tag 220 (235 + 4*e) (252 + 4*e) (count t) j ∧
        x = .acc ⟨word t j e, .write .weak (value make (o j).1 (o j).2 e)⟩)) := by
  obtain ⟨j, hj, ⟨hi, hp, rfl⟩ | ⟨a, hi, ha⟩⟩ := at_record hit
  · obtain ⟨hk, hl, eq⟩ := read_only own
    exact ⟨j, hj, hk, .inl ⟨hl, hi, hp, eq⟩⟩
  · obtain ⟨hk, e, he, hl, eq, hp, hx⟩ := from_write ha own
    exact ⟨j, hj, hk, .inr ⟨e, he, hl, hi.trans eq, hp, hx⟩⟩

end Lachesis.TopkMask.Stage
#print axioms Lachesis.TopkMask.Stage.classify
#print axioms Lachesis.TopkMask.Stage.write
