import Kernels.SpeculativeTree.CoarseStageTrace
import Kernels.SpeculativeTree.ChunkSum

/-! # The arithmetic of the two traversals by thread zero

Residual words, including padding, are nonnegative and at most +∞.
Each add is therefore deterministic. A NaN at the product makes every
strict comparison false, regardless of its payload. -/

namespace Lachesis.SpeculativeTree.CoarseStage
open Front Flow
open Lachesis.Float
open Chunk (weights)

variable {x : Batch} {b c y : Nat}

theorem pref_le (x : Batch) (b c : Nat) : pref x b c ≤ 0x7f800000 :=
  Chunk.sequential_le (Chunk.chunkSum_le x b) _

theorem sum_exact {s : Nat} (hs : s < 2) {w : Nat}
    (hw : Chunk.add.gives [pref x b c,plane x b s c] w) : w = pref x b (c+1) := by
  rw [plane,ite_eq_left hs] at hw
  rw [pref,sequential_succ]
  exact (Chunk.sum_word (pref_le x b c) (Chunk.chunkSum_le x b c)).2.2 _ hw

private theorem hit_lt {i : Nat}
    (h : (List.range' (4096*c) 4096).reverse.find? (fun z => below 0 (weights x b z)) = some i) :
    i < x.vocab := by
  have hp := List.find?_some h
  by_contra! he
  rw [weights,residual,ite_eq_right (not_lt.mpr he)] at hp
  exact (by decide : ¬below 0 0) hp

theorem max_cases (x : Batch) (b c : Nat) :
    plane x b 2 c = 2^32-1 ∨ plane x b 2 c < x.vocab := by
  change chunkMax (weights x b) c = _ ∨ chunkMax (weights x b) c < _
  unfold chunkMax
  cases h : (List.range' (4096*c) 4096).reverse.find? (fun z => below 0 (weights x b z)) with
  | none => exact .inl rfl
  | some i => exact .inr (hit_lt h)

theorem plane_lt (hv : x.vocab ≤ 2097152) (b : Nat) (s : Nat) (hs : s < 3) (c : Nat) :
    plane x b s c < 2^32 := by
  by_cases h : s < 2
  · rw [plane,ite_eq_left h]
    exact lt_of_le_of_lt (Chunk.chunkSum_le x b c) (by decide)
  have := max_cases x b c
  rw [show s = 2 by omega]
  omega

theorem best_next (hv : x.vocab ≤ 2097152) (b c : Nat) :
    best x b (c+1) = if plane x b 2 c = 2^32-1 then best x b c else plane x b 2 c := by
  have join (p : Nat → Bool) (a d : List Nat) :
      (a++d).find? p = ((a.find? p).or (d.find? p)) := by
    induction a with
    | nil => rfl
    | cons i is ih => simp only [List.cons_append,List.find?_cons,ih]; split <;> rfl
  have part : List.range (4096*(c+1)) = List.range (4096*c) ++ List.range' (4096*c) 4096 := by
    rw [List.range_eq_range',List.range_eq_range',Nat.mul_succ]
    simpa using (List.range'_append_1 (s:=0) (m:=4096*c) (n:=4096)).symm
  change _ = if chunkMax (weights x b) c = 2^32-1 then _ else chunkMax (weights x b) c
  rw [best,part,List.reverse_append,join,chunkMax]
  cases h : (List.range' (4096*c) 4096).reverse.find? (fun z => below 0 (weights x b z)) with
  | none => rfl
  | some i =>
    have hi := hit_lt h
    rw [Option.getD_some,ite_eq_right (by omega)]
    rfl

theorem select_best (hv : x.vocab ≤ 2097152) (b c : Nat) :
    let z := plane x b 2 c
    let old := best x b c
    let present := (AluOp.setp .ne 32 false).apply [z,4294967295]
    let valid := (AluOp.setp .lt 32 true).apply [z,x.vocab]
    (AluOp.selp).apply [(AluOp.selp).apply [z,old,valid],old,present] = best x b (c+1) := by
  dsimp only
  rw [best_next hv]
  rcases max_cases x b c with he|he
  · rw [he,ite_eq_left rfl]
    rfl
  rw [ite_eq_right (by omega),a_ne,a_lts,a_sel_ind,a_sel_ind,ite_eq_left (by omega)]
  exact ite_eq_left (by unfold toInt; split <;> split <;> omega)

private theorem greater (x y : Ex) : (x.cmp y = some .gt) ↔ y.cmp x = some .lt := by
  have h : y.cmp x = (x.cmp y).map Ordering.swap := by
    cases x <;> cases y <;> simp only [Ex.cmp,Option.map_none,Option.map_some,Option.some.injEq]
    · rename_i s t; cases s <;> cases t <;> rfl
    · split <;> rfl
    · split <;> rfl
    · rw [min_comm]; exact Std.OrientedCmp.eq_swap
  rw [h]
  rcases x.cmp y with _|_|_|_ <;> decide

theorem threshold (hy : f32.ex false y = f32.ex false (scaled x b)) (c : Nat) :
    (AluOp.fsetp ⟨false,false,true,false⟩ f32 false 1).apply [pref x b (c+1),y] =
      if test x b c then 1 else 0 := by
  change (if (⟨false,false,true,false⟩ : Rel).holds
    ((f32.ex false (pref x b (c+1))).cmp (f32.ex false y)) then 1 else 0) = _
  simp only [hy,test,below,beq_iff_eq,←greater]
  rcases (f32.ex false (pref x b (c+1))).cmp (f32.ex false (scaled x b)) with _|_|_|_ <;> rfl

theorem crossing_lt (h : crossing x b = some c) : c < x.chunks :=
  List.mem_range.mp (List.mem_of_find?_eq_some h)

theorem limit_le (x : Batch) (b : Nat) : limit x b ≤ x.chunks := by
  rw [limit]
  cases h : crossing x b with
  | none => exact le_rfl
  | some c => exact (crossing_lt h).le

theorem before_limit (h : c < limit x b) : ¬test x b c := by
  have hm : c ∈ List.range x.chunks := List.mem_range.mpr (lt_of_lt_of_le h (limit_le x b))
  unfold limit crossing at h
  cases he : (List.range x.chunks).find? (test x b) with
  | none => exact List.find?_eq_none.mp he _ hm
  | some i =>
    rw [he,Option.getD_some] at h
    obtain ⟨_,xs,ys,hs,hno⟩ := List.find?_eq_some_iff_append.mp he
    have ord := List.pairwise_lt_range (n := x.chunks)
    rw [hs] at hm ord
    rcases List.mem_append.mp hm with hh|hh
    · simpa using hno c hh
    rcases List.mem_cons.mp hh with eq|hy
    · omega
    have := (List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1).1 c hy
    omega

end Lachesis.SpeculativeTree.CoarseStage
