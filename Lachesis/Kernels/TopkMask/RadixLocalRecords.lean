import Kernels.TopkMask.RadixVisit
import Kernels.TopkMask.RadixCount
import Kernels.TopkMask.Tape

/-! # Inverting the sequence of histogram contributions

A visit consumes a reply for the load, and one more only on the
increment path. Packing the replies by visit ordinal gives one entry
per staged key even when some increments are skipped. -/

namespace Lachesis.TopkMask.Radix
open Front

def loaded (x : Told × Pick) (i : Nat) : Nat :=
  (x.1.own i).loaded 4 (x.2.num i)

namespace Local

structure Data where
  read : Told × Pick
  old : Val

variable {S : Launches} (t : S.Thread) (d p : Nat)

def test (d p v : Nat) :=
  AluOp.apply (.setp .ne 32 true) [AluOp.apply (.and 32) [v, mask d],p]

def entry (j : Nat) (x : Data) : Actions :=
  let v := loaded x.read 0
  let N := Lane.countVisits t
  (VectorPass.tag 396 412 421 N j, Action.reads [Lane.keyWord t j] x.read.1) ::
    if test d p v = 0 then
      [(VectorPass.tag 405 420 429 N j, Action.add (Lane.sharedWord t (4 * digit d v)) 1 x.old true)]
    else []

def entries (x : Nat → Data) : Actions :=
  (List.range (Lane.countVisits t)).flatMap fun j => entry t d p j (x j)

private theorem one (j : Nat) (tail : Route) (m : Nat) (o : Replies) :
    ∃ o', visit t d p j tail m o =
      entry t d p j ⟨o 0,(o 1).1.own 0⟩ ++ tail m o' := by
  let v := loaded (o 0) 0
  let step := fun i => o (i+1)
  let add := Script.ask (VectorPass.tag 405 420 429 (Lane.countVisits t) j)
    fun n y _ => (Action.add (Lane.sharedWord t (4 * digit d v)) 1 (y.own 0) true,n,tail)
  let head := (VectorPass.tag 396 412 421 (Lane.countVisits t) j,
    Action.reads [Lane.keyWord t j] (o 0).1)
  change ∃ o', head :: (if test d p v = 0 then add else tail) m step = _
  dsimp only [entry]
  by_cases yes : test d p v = 0
  · refine ⟨fun i => o (i+2), ?_⟩
    rw [ite_eq_left yes,ite_eq_left yes]
    rfl
  · refine ⟨step, ?_⟩
    rw [ite_eq_right yes,ite_eq_right yes]
    rfl

private theorem fold (tail : Route) (m k j : Nat) (o : Replies) :
    ∃ (x : Nat → Data) (o' : Replies), (List.range' j k).foldr (visit t d p) tail m o =
      (List.range' j k).flatMap (fun b => entry t d p b (x b)) ++ tail m o' := by
  induction k generalizing j o with
  | zero => exact ⟨fun _ => ⟨o 0,(o 0).1.own 0⟩,o,rfl⟩
  | succ k ih =>
    let next := (List.range' (j+1) k).foldr (visit t d p) tail
    obtain ⟨w, first⟩ := one t d p j next m o
    obtain ⟨x, z, rest⟩ := ih (j+1) w
    let y := fun b => if b = j then (⟨o 0,(o 1).1.own 0⟩ : Data) else x b
    have suffix : (List.range' (j+1) k).flatMap (fun b => entry t d p b (y b)) =
        (List.range' (j+1) k).flatMap (fun b => entry t d p b (x b)) := by
      apply List.flatMap_congr
      intro b hb
      have := List.left_le_of_mem_range' hb
      rw [show y b = x b from ite_eq_right (by omega)]
    refine ⟨y,z,?_⟩
    unfold next at first
    rw [List.range'_succ,List.foldr_cons,first,rest,List.flatMap_cons,suffix,
      List.append_assoc,show y j = ⟨o 0,(o 1).1.own 0⟩ from ite_eq_left rfl]

theorem records (tail : Route) (m : Nat) (o : Replies) :
    ∃ (x : Nat → Data) (o' : Replies), remaining t d p tail 0 m o = entries t d p x ++ tail m o' := by
  rw [remaining, Nat.sub_zero]
  simp only [entries,List.range_eq_range']
  exact fold t d p tail m _ _ o

end Local

/-- Once a staged key and the shared prefix have been identified, the
target of the optional atomic is exactly the matching bin. -/
theorem Prefix.visit {size : Nat} {x : Nat → Nat} {n d p rank u j : Nat}
    (h : Prefix size x n d p rank) :
    (Local.test d p (key (x j)) = 0 ∧ Local.digit d (key (x j)) = u) ↔ hits x d p u j := by
  rw [← h.contributes, bin_offset (key_lt _)]
  unfold Local.digit
  rw [Nat.mod_eq_of_lt (key_lt _)]
  exact and_congr Iff.rfl (by omega)

end Lachesis.TopkMask.Radix
#print axioms Lachesis.TopkMask.Radix.Local.records
#print axioms Lachesis.TopkMask.Radix.Prefix.visit
