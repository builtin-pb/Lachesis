import Kernels.FA4SplitContext.MatrixIssue
import Kernels.FA4SplitContext.MatrixCommit
import Kernels.FA4SplitContext.W15Word

/-! # Matrix inputs avoid the control words, even on an unfinished tile -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Overlay
open Front Flow Prepare Tile
open Dispatch (Location Record)
variable {pc x m i j k n : Nat} {r : Record} {z : Mma} {A B : List Location}

def Bottom (x : Nat) (r : Record) : Prop :=
  ∀ b ∈ r.unit.flatten, ∀ y o, o<272 →
    (some 1,Loc.byte "__dynamic_shmem__0" (some (y,none)) o) ∈ b.fp →
    x=y ∧ r.own=[[.issue .commit]] ∧ ∃ v, b = .signal b.fp (.mb 1 0) v

private def Above (A : List Location) : Prop :=
  ∀ y o, o<272 → (some 1,Loc.byte "__dynamic_shmem__0" (some (y,none)) o) ∉ A

private theorem data {f : Nat → Nat → Nat → Nat} (high : ∀ r k b, 272≤f r k b) :
    Above (Matrix.operand x m f) := by
  intro y o low hit
  obtain ⟨r,_,hr⟩ := List.mem_flatMap.mp hit
  obtain ⟨k,_,hk⟩ := List.mem_flatMap.mp hr
  obtain ⟨b,_,eq⟩ := List.mem_map.mp hk
  have := high r k b
  simp at eq
  omega

private theorem cells : Above (Matrix.cells x i n) := by
  intro y o _ hit
  obtain ⟨l,mem,eq⟩ := List.mem_map.mp hit
  obtain ⟨_,_,_,_,rfl⟩ := mem_rectangle.mp mem
  cases eq

private theorem multiple (left : Above A) (right : Above B)
    (shape : (Matrix.multiply pc x z A B).shape m r) : Bottom x r := by
  obtain ⟨_,_,_,_,rfl⟩ := shape
  intro b hb y o lo hit
  simp only [List.flatten_cons,List.flatten_nil,List.append_nil,List.mem_append,List.mem_singleton] at hb
  rcases hb with hb|rfl
  · obtain ⟨⟨⟨fp,tag⟩,_⟩,hi,rfl⟩ := List.mem_map.mp hb
    have mem := List.fst_mem_of_mem_zipIdx hi
    change (fp,tag) ∈ inputFP z.aTmem z.accumulate A B (Matrix.cells x z.d z.n) at mem
    change _ ∈ fp at hit
    rcases List.mem_cons.mp mem with eq|rest
    · cases eq; exact (left y o lo hit).elim
    rcases List.mem_cons.mp rest with eq|rest
    · cases eq; exact (right y o lo hit).elim
    split at rest
    · cases List.mem_singleton.mp rest; exact (cells y o lo hit).elim
    contradiction
  exact (cells y o lo hit).elim

theorem Bottom.score (shape : (Matrix.score pc x i j k).shape m r) : Bottom x r :=
  multiple (data (fun _ _ _ => by unfold Matrix.atByte Matrix.queries; omega))
    (data (fun _ _ _ => by unfold Matrix.atByte Matrix.buffer; omega)) shape

theorem Bottom.sum {acc} (shape : (Matrix.sum pc x i j k acc).shape m r) : Bottom x r :=
  multiple cells (data (fun _ _ _ => by unfold Matrix.atByte Matrix.buffer; omega)) shape

theorem Bottom.signal (shape : (Matrix.signal pc x i).shape m r) : Bottom x r := by
  obtain ⟨v,rfl⟩ := shape
  intro b hb y o lo hit
  simp only [List.flatten_cons,List.flatten_nil,List.append_nil,List.mem_singleton] at hb
  subst b
  change _ ∈ shared x i 8 at hit
  obtain ⟨_,_,eq⟩ := W15.shared_byte hit
  simp at eq
  exact ⟨by omega,rfl,v,rfl⟩

end Lachesis.FA4SplitContext.Corr.Fix.Overlay
#print axioms Lachesis.FA4SplitContext.Corr.Fix.Overlay.Bottom.score
