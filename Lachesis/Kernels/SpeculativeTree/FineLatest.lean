import Kernels.SpeculativeTree.FineFold

/-! # Signed maxima for the fallback token

Every empty subinterval yields the same preceding positive token, or
-1. This identity is smaller than every newly tested index. -/

namespace Lachesis.SpeculativeTree.Fine
open Front Flow
open Chunk (base weights smax)
open CoarseStage (best)

def latest (x : Batch) (b c i n : Nat) : Nat :=
  ((List.range' i n).reverse.find? fun z => below 0 (weights x b z)).getD (best x b c)

def recent (x : Batch) (b c u : Nat) := latest x b c (base c u) 4

def warpLatest (x : Batch) (b c w : Nat) := latest x b c (4096*c+128*w) 128

def latestThrough (x : Batch) (b c w : Nat) := latest x b c (4096*c) (128*w)

variable {x : Batch} {b c i n k : Nat}

theorem prev_le (x : Batch) (b c : Nat) :
    best x b c = 2^32-1 ∨ best x b c < 4096*c := by
  unfold best
  cases h : (List.range (4096*c)).reverse.find? (fun z => below 0 (weights x b z)) with
  | none => exact .inl rfl
  | some z => exact .inr (List.mem_range.mp (List.mem_reverse.mp (List.mem_of_find?_eq_some h)))

theorem latest_le (x : Batch) (b c i n : Nat) (hi : 4096*c ≤ i) :
    latest x b c i n = 2^32-1 ∨ latest x b c i n < i+n := by
  unfold latest
  cases h : (List.range' i n).reverse.find? (fun z => below 0 (weights x b z)) with
  | none =>
    rw [Option.getD_none]
    have := prev_le x b c
    omega
  | some z =>
    have hm := List.mem_of_find?_eq_some h
    rw [List.mem_reverse,List.mem_range'_1] at hm
    exact .inr hm.2

theorem latest_small (x : Batch) (b : Nat) (hi : 4096*c ≤ i) (h : i+n ≤ 2^31) :
    latest x b c i n < 2^32 := by
  have := latest_le x b c i n hi
  omega

private theorem split_find (p : Nat → Bool) (a d : List Nat) :
    (a++d).find? p = ((a.find? p).or (d.find? p)) := by
  induction a with
  | nil => rfl
  | cons y ys ih => simp only [List.cons_append,List.find?_cons,ih]; split <;> rfl

theorem latest_append (x : Batch) (b c i n k : Nat) :
    latest x b c i (n+k) =
      ((List.range' (i+n) k).reverse.find? (fun z => below 0 (weights x b z))).getD
        (latest x b c i n) := by
  unfold latest
  rw [← List.range'_append_1,List.reverse_append,split_find]
  cases (List.range' (i+n) k).reverse.find? (fun z => below 0 (weights x b z)) <;> rfl

theorem latest_succ (x : Batch) (b c i n : Nat) :
    AluOp.selp.apply [i+n,latest x b c i n,ind (below 0 (weights x b (i+n)))] =
      latest x b c i (n+1) := by
  rw [latest_append,a_sel_ind]
  cases h : below 0 (weights x b (i+n)) <;> simp [List.range'_succ,h]

private theorem cat (x : Batch) (b : Nat) (hi : 4096*c ≤ i) (h : i+n+k ≤ 2^31) :
    smax (latest x b c i n) (latest x b c (i+n) k) = latest x b c i (n+k) := by
  have left : latest x b c i n = best x b c ∨
      i ≤ latest x b c i n ∧ latest x b c i n < i+n := by
    unfold latest
    cases e : (List.range' i n).reverse.find? (fun z => below 0 (weights x b z)) with
    | none => exact .inl rfl
    | some z =>
      have hm := List.mem_of_find?_eq_some e
      rw [List.mem_reverse,List.mem_range'_1] at hm
      exact .inr hm
  have eq (a d) : smax a d = if toInt 32 a < toInt 32 d then d%2^32 else a%2^32 := by
    simp only [smax,AluOp.apply,Cmp.on,Cmp.test,↓reduceIte,decide_eq_true_eq]
  rw [eq,latest_append]
  have := prev_le x b c
  generalize latest x b c i n = a at left ⊢
  unfold latest
  cases e : (List.range' (i+n) k).reverse.find? (fun z => below 0 (weights x b z)) with
  | none => simp only [Option.getD_none,toInt]; split_ifs <;> omega
  | some z =>
    have hm := List.mem_of_find?_eq_some e
    rw [List.mem_reverse,List.mem_range'_1] at hm
    simp only [Option.getD_some,toInt]; split_ifs <;> omega

private theorem from_min (x : Batch) (b : Nat) (hi : 4096*c ≤ i) (h : i+n ≤ 2^31) :
    smax (2^31) (latest x b c i n) = latest x b c i n := by
  have hm := latest_le x b c i n hi
  have lt : toInt 32 (2^31) < toInt 32 (latest x b c i n) := by
    change (-2147483648 : ℤ) < _
    unfold toInt
    split <;> omega
  have yes : Cmp.gt.on 32 true (latest x b c i n) (2^31) = true := decide_eq_true lt
  change (if Cmp.gt.on 32 true (latest x b c i n) (2^31) then
    latest x b c i n % 2^32 else (2^31) % 2^32) = _
  rw [ite_eq_left yes,Nat.mod_eq_of_lt (latest_small x b hi h)]

private theorem lane_fold (x : Batch) (b : Nat) (hi : 4096*c ≤ i) (h : i+4*(n+1) ≤ 2^31) :
    ((List.range (n+1)).map fun l => latest x b c (i+4*l) 4).foldl smax (2^31) =
      latest x b c i (4*(n+1)) := by
  induction n with
  | zero => exact from_min x b hi h
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.foldl_append,ih (by omega),List.map_singleton,
      List.foldl_cons,List.foldl_nil,cat (n:=4*(n+1)) (k:=4) x b hi (by omega),Nat.mul_succ 4 (n+1)]

theorem latest_fit (x : Batch) (b : Nat) (hc : c < 512) :
    Fold (.max 32 true) (warpLatest x b c) (latestThrough x b c) := by
  refine ⟨rfl,fun _ hw => latest_small x b (by omega) (by omega),rfl,?_⟩
  intro w hw _ v
  have eq : smax (latestThrough x b c w) (warpLatest x b c w) = latestThrough x b c (w+1) := by
    unfold latestThrough warpLatest
    rw [cat x b le_rfl (by omega),Nat.mul_succ 128 w]
  rw [Flow.gives_apply (by rfl : (AluOp.max 32 true).unspec _ = none)]
  exact (congrArg (v = ·) eq).to_iff

theorem latest_end (x : Batch) (b c : Nat) : latestThrough x b c 32 = best x b (c+1) := by
  have part : List.range (4096*(c+1)) = List.range (4096*c) ++ List.range' (4096*c) 4096 := by
    rw [List.range_eq_range',List.range_eq_range',Nat.mul_succ]
    simpa using (List.range'_append_1 (s:=0) (m:=4096*c) (n:=4096)).symm
  unfold latestThrough latest best
  rw [show 128*32 = (4096:Nat) by decide,part,List.reverse_append,split_find]
  cases (List.range' (4096*c) 4096).reverse.find? (fun z => below 0 (weights x b z)) <;> rfl

def proposes (x : Batch) (b c w l : Nat) := recent x b c (32*w+l)

theorem warp_redux (x : Batch) (b : Nat) (hc : c < 512) {w : Nat} (hw : w < 32) :
    reduxOf (.max 32 true) (2^31) (table 611 (proposes x b c w)) = warpLatest x b c w := by
  let f (l : Nat) := latest x b c (4096*c+128*w+4*l) 4
  let ins := table 611 (proposes x b c w)
  have vals : ((List.finRange 32).filterMap fun l => (ins l).map (·.arg)) =
      (List.range 32).map f := by
    have eq (l : Fin 32) : (ins l).map (·.arg) = some (f l.val) := by
      change some (latest x b c (base c (32*w+l.val)) 4) = _
      rw [show base c (32*w+l.val) = 4096*c+128*w+4*l.val by unfold base; omega]
    simp only [eq,List.filterMap_eq_map']
    rw [← List.map_coe_finRange_eq_range,List.map_map]
    rfl
  change ((List.finRange 32).filterMap fun l => (ins l).map (·.arg)).foldl smax (2^31) = _
  rw [vals]
  exact lane_fold (i:=4096*c+128*w) (n:=31) x b (by omega) (by omega)

end Lachesis.SpeculativeTree.Fine
