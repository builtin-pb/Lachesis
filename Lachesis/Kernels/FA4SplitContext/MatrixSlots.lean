import Kernels.FA4SplitContext.MatrixIndex

/-! # Decomposing the matrix script at its product instructions

Offsets count the entries of the script. The full 12-entry run can
be treated as a single interval. -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Index
open Front Flow Prepare
open Dispatch (Location)
variable {e : Env Reg Location} {x u n j k d i : Nat}

open Dispatch (Record)
variable {y : Entry Location} {r : Record} {m o pc b : Nat}
  {xs ys : List (Entry Location)} {P : Nat → Prop}

def Fires (y : Entry Location) : Prop :=
  ∃ m r, y.shape m r ∧ r.unit ≠ [] ∧ ∃ a b h, Ev.issue (.mma a b h) ∈ r.own.flatten

def Slots (xs : List (Entry Location)) (o : Nat) (P : Nat → Prop) :=
  ∀ ⦃i y⦄, xs[i]?=some y → Fires y → P (o+i)

namespace Slots

theorem nil : Slots [] o P := by intro i y; simp

theorem append : Slots (xs++ys) o P ↔ Slots xs o P ∧ Slots ys (o+xs.length) P := by
  constructor
  · intro all
    constructor
    · intro i y get fire
      refine all ?_ fire
      rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp get).1]
    intro i y get fire
    rw [Nat.add_assoc]
    refine all ?_ fire
    rwa [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
  rintro ⟨left,right⟩ i y get fire
  rcases lt_or_ge i xs.length with lt|ge
  · rw [List.getElem?_append_left lt] at get
    exact left get fire
  rw [List.getElem?_append_right ge] at get
  simpa [Nat.add_assoc,Nat.add_sub_of_le ge] using right get fire

theorem cons : Slots (y::xs) o P ↔ (Fires y → P o) ∧ Slots xs (o+1) P := by
  constructor
  · intro all
    refine ⟨all (i:=0) rfl,?_⟩
    intro i y get fire
    rw [show o+1+i=o+(i+1) by omega]
    exact all (i:=i+1) get fire
  rintro ⟨head,tail⟩ (_|i) y get fire
  · cases Option.some.inj get
    exact head fire
  rw [show o+(i+1)=o+1+i by omega]
  exact tail (i:=i) get fire

theorem swap {op} : ¬ Fires (exchange e pc op) := by
  rintro ⟨_,_,⟨_,_,_,_,rfl|⟨rfl,_⟩|⟨rfl,_⟩⟩,h,_⟩ <;> exact (h rfl).elim

theorem test {ls : List Location} {odd} : ¬ Fires (observe pc ls odd) := by
  rintro ⟨_,_,⟨_,_,rfl⟩,h,_⟩; exact h rfl

theorem fence {op} : ¬ Fires (fenceAt pc op) := by
  rintro ⟨_,_,rfl,h,_⟩; exact h rfl

theorem commit : ¬ Fires (signal pc x b) := by
  rintro ⟨_,_,⟨_,rfl⟩,_,_,_,_,h⟩; simp at h

theorem run_length :
    (products e e.lane pc x u b).length=12 := by
  simp only [products,List.length_flatMap,Function.comp_def,only,if_pos rfl,
    List.length_singleton,List.map_const',List.length_range',List.sum_replicate_nat]
  try rfl

theorem run (all : ∀ d<12, P (o+d)) : Slots (products e e.lane pc x u b) o P := by
  intro i y get _
  apply all
  have len := (List.getElem?_eq_some_iff.mp get).1
  rwa [run_length] at len

end Slots

def Chosen (n i : Nat) :=
  ∃ u<2, ∃ j≤n, (∃ d<12, i=q u j d) ∨ ∃ d<4, i=v n u j d

end Lachesis.FA4SplitContext.Tile.Matrix.Index
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Index.Slots.run
