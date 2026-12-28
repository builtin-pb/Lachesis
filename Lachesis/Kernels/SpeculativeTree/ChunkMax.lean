import Kernels.SpeculativeTree.ChunkTrace

/-! # The signed maximum is the last positive residual

Structural concatenation works for the four token ids, the 32 lanes
and the 32 shared words. Empty intervals use -1. The signed reduction
itself starts at INT_MIN, which disappears on the first lane. -/

namespace Lachesis.SpeculativeTree.Chunk

private def last (r : Nat → Nat) (i n : Nat) : Nat :=
  ((List.range' i n).reverse.find? fun z => below 0 (r z)).getD (2^32-1)

variable {r : Nat → Nat} {i n k : Nat}

private theorem last_cases (r : Nat → Nat) (i n : Nat) :
    last r i n = 2^32-1 ∨ (i ≤ last r i n ∧ last r i n < i+n) := by
  unfold last
  cases h : (List.range' i n).reverse.find? (fun z => below 0 (r z)) with
  | none => exact .inl rfl
  | some w =>
    have hm := List.mem_of_find?_eq_some h
    rw [List.mem_reverse,List.mem_range'_1] at hm
    exact .inr hm

private theorem small (r : Nat → Nat) (h : i+n ≤ 2^31) : last r i n < 2^32 := by
  have := last_cases r i n
  omega

private theorem cat (r : Nat → Nat) (h : i+n+k ≤ 2^31) :
    smax (last r i n) (last r (i+n) k) = last r i (n+k) := by
  have split (p : Nat → Bool) (a b : List Nat) :
      (a++b).find? p = ((a.find? p).or (b.find? p)) := by
    induction a with
    | nil => rfl
    | cons y ys ih => simp only [List.cons_append,List.find?_cons,ih]; split <;> rfl
  have part : last r i (n+k) =
      ((List.range' (i+n) k).reverse.find? (fun z => below 0 (r z))).getD (last r i n) := by
    unfold last
    rw [← List.range'_append_1,List.reverse_append,split]
    cases (List.range' (i+n) k).reverse.find? (fun z => below 0 (r z)) <;> rfl
  rw [part]
  have first := last_cases r i n
  have eq : smax (last r i n) (last r (i+n) k) =
      if toInt 32 (last r i n) < toInt 32 (last r (i+n) k)
      then last r (i+n) k % 2^32 else last r i n % 2^32 := by
    simp only [smax,AluOp.apply,Cmp.on,Cmp.test,↓reduceIte,decide_eq_true_eq]
  rw [eq]
  generalize last r i n = a at first ⊢
  unfold last
  cases e : (List.range' (i+n) k).reverse.find? (fun z => below 0 (r z)) with
  | none => simp only [Option.getD_none,toInt]; split_ifs <;> omega
  | some z =>
    have hm := List.mem_of_find?_eq_some e
    rw [List.mem_reverse,List.mem_range'_1] at hm
    simp only [Option.getD_some,toInt]; split_ifs <;> omega

private theorem first (r : Nat → Nat) (h : i+n ≤ 2^31) :
    smax (2^31) (last r i n) = last r i n := by
  have hm := last_cases r i n
  have lt : toInt 32 (2^31) < toInt 32 (last r i n) := by
    change (-2147483648 : ℤ) < _
    unfold toInt
    split <;> omega
  have yes : Cmp.gt.on 32 true (last r i n) (2^31) = true := decide_eq_true lt
  change (if Cmp.gt.on 32 true (last r i n) (2^31) then last r i n % 2^32 else (2^31) % 2^32) = _
  rw [ite_eq_left yes,Nat.mod_eq_of_lt (small r h)]

private theorem local_last (r : Nat → Nat) (h : i+4 ≤ 2^31) :
    localMax r i = last r i 4 := by
  have one (z) : key r z = last r z 1 := by simp [key,last,List.range'_succ]; split <;> rfl
  rw [localMax,one,one,one,one,cat (i:=i) (n:=1) (k:=1) r (by omega),
    cat (i:=i+2) (n:=1) (k:=1) r (by omega),cat (i:=i) (n:=2) (k:=2) r h]

private theorem lanes (r : Nat → Nat) (h : i+4*(n+1) ≤ 2^31) :
    ((List.range (n+1)).map fun l => last r (i+4*l) 4).foldl smax (2^31) =
      last r i (4*(n+1)) := by
  induction n with
  | zero => exact first r h
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.foldl_append,ih (by omega),List.map_singleton,
      List.foldl_cons,List.foldl_nil,cat (i:=i) (n:=4*(n+1)) (k:=4) r (by omega),Nat.mul_succ 4 (n+1)]

variable {x : Batch} {b c : Nat} {d : Nat → Trace}

private theorem warp (fits : ∀ u < 1024, (d u).Fits x b c u)
    (hm : Matched d) (hc : c < 512) {w : Nat} (hw : w < 32) :
    (d (32*w)).subtotal 2 = last (weights x b) (4096*c+128*w) 128 := by
  let r := weights x b
  let f (l : Nat) := last r (4096*c+128*w+4*l) 4
  have vals : ((List.finRange 32).filterMap fun l =>
      ((d (32*w)).redux.ins l).map (·.arg)) = (List.range 32).map f := by
    have eq (l : Fin 32) : ((d (32*w)).redux.ins l).map (·.arg) = some (f l.val) := by
      have he := hm (32*w) (by omega) 14 (by decide) rfl l
      change (d (32*w)).redux.ins l =
          some ⟨228,(d (32*(32*w/32)+l.val)).high % 2^32⟩ at he
      rw [show 32*(32*w/32) = 32*w by omega] at he
      rw [he,Option.map_some,(fits _ (by omega)).high,local_last _ (by unfold base; omega),
        Nat.mod_eq_of_lt (small _ (by unfold base;omega))]
      rw [show base c (32*w+l.val) = 4096*c+128*w+4*l.val by unfold base; omega]
    simp only [eq,List.filterMap_eq_map']
    rw [← List.map_coe_finRange_eq_range,List.map_map]
    rfl
  change ((List.finRange 32).filterMap fun l => ((d (32*w)).redux.ins l).map (·.arg)).foldl smax
    (2^31) = _
  rw [vals]
  exact lanes (i:=4096*c+128*w) (n:=31) r (by omega)

theorem result_max (fits : ∀ u < 1024, (d u).Fits x b c u)
    (hm : Matched d) (hs : Shared d) (hc : c < 512) :
    (d 0).result 2 = chunkMax (weights x b) c := by
  let r := weights x b
  have hg := (fits 0 (by decide)).shared rfl 2 (by decide)
  have step : ∀ i < 32, ((d 0).collect 2).acc i = last r (4096*c) (128*(i+1)) := by
    intro i
    induction i with
    | zero =>
      intro _
      exact hg.start.trans (warp fits hm hc (w:=0) (by decide))
    | succ i ih =>
      intro hi
      have hr := hs 2 (by decide) (i+1) (by omega) hi
      rw [warp fits hm hc hi,Nat.mod_eq_of_lt (small _ (by omega))] at hr
      have h := hg.step i (by omega) _ hr
      change (AluOp.max 32 true).gives _ _ = true at h
      have he := (Flow.gives_apply (by rfl : (AluOp.max 32 true).unspec _ = none)).mp h
      rw [he,ih (by omega),Nat.mod_eq_of_lt (small _ (by omega))]
      exact (cat (i:=4096*c) (n:=128*(i+1)) (k:=128) r (by omega)).trans
        (by rw [Nat.mul_succ 128 (i+1)])
  rw [Trace.result,step 31 (by decide),Nat.mod_eq_of_lt (small _ (by omega))]
  rfl

end Lachesis.SpeculativeTree.Chunk
