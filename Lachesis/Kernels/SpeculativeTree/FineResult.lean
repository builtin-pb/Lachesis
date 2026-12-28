import Kernels.SpeculativeTree.CoarseStageBits
import Kernels.SpeculativeTree.DrawResidual

/-! # The two final shared words

Each change of the fine comparison bit proposes an index to atomicMin,
including changes back to false. The first change from the initial false
is a hit. If the word remains V, use the last positive word through
the crossing chunk (all chunks when none crosses). -/

namespace Lachesis.SpeculativeTree.Fine
open Front CoarseStage
open Chunk (weights)

def hit (x : Batch) (b c z : Nat) :=
  below 0 (weights x b z) && below (scaled x b) (fp .add (pref x b c) (inclusive (weights x b) z))

def changeAt (x : Batch) (b c z : Nat) :=
  (hit x b c z) ^^ (decide (4096*c < z) && hit x b c (z-1))

def first (x : Batch) (b c : Nat) :=
  (List.range' (4096*c) (min x.vocab (4096*(c+1))-4096*c)).find? (hit x b c)

def index (x : Batch) (b : Nat) :=
  ((crossing x b).bind (first x b)).getD x.vocab

def through (x : Batch) (b : Nat) :=
  match crossing x b with
  | some c => c+1
  | none => x.chunks

def fallback (x : Batch) (b : Nat) := best x b (through x b)

def result (x : Batch) (b : Nat) :=
  if index x b = x.vocab then
    if fallback x b = 2^32-1 then x.vocab-1 else fallback x b
  else index x b

variable {x : Batch} {b c z : Nat}

theorem hit_lt (h : hit x b c z) : z < x.vocab := by
  have hp := (Bool.and_eq_true _ _ |>.mp h).1
  by_contra! he
  rw [weights,residual,ite_eq_right he.not_gt] at hp
  contradiction

theorem index_le (x : Batch) (b : Nat) : index x b ≤ x.vocab := by
  unfold index
  cases he : crossing x b with
  | none => exact le_rfl
  | some c =>
    simp only [Option.bind_some]
    cases hz : first x b c with
    | none => exact le_rfl
    | some z => exact (hit_lt (List.find?_some hz)).le

theorem best_cases (x : Batch) (b c : Nat) : best x b c = 2^32-1 ∨ best x b c < x.vocab := by
  unfold best
  cases hz : (List.range (4096*c)).reverse.find? (fun z => below 0 (weights x b z)) with
  | none => exact Or.inl rfl
  | some z =>
    have hp := List.find?_some hz
    right
    change z < x.vocab
    by_contra! he
    rw [weights,residual,ite_eq_right he.not_gt] at hp
    contradiction

theorem result_lt (hv : 0 < x.vocab) (b : Nat) : result x b < x.vocab := by
  have := index_le x b
  have : fallback x b = 2^32-1 ∨ fallback x b < x.vocab := best_cases _ _ _
  unfold result
  split_ifs <;> omega

private theorem last_through (hv : x.vocab ≤ 2097152) {n : Nat}
    (hn : n = min x.vocab (4096*c)) :
    (if best x b c = 2^32-1 then x.vocab-1 else best x b c) =
      ((List.range n).reverse.find? fun z => below 0 (weights x b z)).getD (x.vocab-1) := by
  have part : List.range (4096*c) = List.range n ++ List.range' n (4096*c-n) := by
    rw [List.range_eq_range',List.range_eq_range']
    symm
    simpa [Nat.add_sub_of_le (show n ≤ 4096*c by omega)] using
      (List.range'_append_1 (s := 0) (m := n) (n := 4096*c-n))
  have no : ((List.range' n (4096*c-n)).reverse.find? (fun z => below 0 (weights x b z))) = none := by
    apply List.find?_eq_none.mpr
    intro i hi
    have := List.mem_range'.mp (List.mem_reverse.mp hi)
    rw [weights,residual,ite_eq_right (by omega)]
    decide
  have join (p : Nat → Bool) (a d : List Nat) :
      (a++d).find? p = ((a.find? p).or (d.find? p)) := by
    induction a with
    | nil => rfl
    | cons i is ih => simp only [List.cons_append,List.find?_cons,ih]; split <;> rfl
  rw [best,part,List.reverse_append,join,no,Option.none_or]
  cases hz : (List.range n).reverse.find? (fun z => below 0 (weights x b z)) with
  | none => rfl
  | some i =>
    have := List.mem_range.mp (List.mem_reverse.mp (List.mem_of_find?_eq_some hz))
    rw [Option.getD_some,ite_eq_right (by omega)]
    rfl

private theorem find_congr {p q : Nat → Bool} {l : List Nat} (h : ∀ i ∈ l, p i = q i) :
    l.find? p = l.find? q := by
  induction l with
  | nil => rfl
  | cons i is ih =>
    rw [List.find?_cons,List.find?_cons,h i List.mem_cons_self,ih]
    exact fun j hj => h _ (List.mem_cons_of_mem _ hj)

theorem result_draw (hv : x.vocab ≤ 2097152) (b : Nat) :
    result x b = draw (weights x b) x.vocab (supplied x b) := by
  let before := fun j : Nat =>
    ((List.range x.chunks).scanl (fun a i => fp .add a (chunkSum (weights x b) i)) 0)[j]?.getD 0
  have hb (j : Nat) (hj : j ≤ x.chunks) : before j = pref x b j := Draw.scan_at _ hj
  have ht : (List.range x.chunks).find?
      (fun i => below (scaled x b) (before (i+1))) = crossing x b := by
    apply find_congr
    intro i hi
    rw [hb _ (List.mem_range.mp hi)]
    rfl
  unfold draw
  dsimp only
  unfold scaled pref before at ht
  rw [← show x.chunks = (x.vocab+4095)/4096 from rfl,Draw.scan_at _ le_rfl,ht]
  unfold result index fallback through
  cases hc : crossing x b with
  | none =>
    simp only [Option.bind_none,Option.getD_none,↓reduceIte]
    exact last_through hv (by unfold Batch.chunks; omega)
  | some c =>
    have h := crossing_lt hc
    simp only [Option.bind_some]
    rw [Draw.scan_at _ h.le]
    change (if (first x b c).getD x.vocab = x.vocab then _ else _) =
      (first x b c).getD _
    cases hz : first x b c with
    | none =>
      simp only [Option.getD_none,↓reduceIte]
      exact last_through hv rfl
    | some z =>
      rw [Option.getD_some,Option.getD_some,ite_eq_right (hit_lt (List.find?_some hz)).ne]

end Lachesis.SpeculativeTree.Fine
