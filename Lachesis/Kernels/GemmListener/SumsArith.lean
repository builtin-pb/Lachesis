import Kernels.GemmListener.Products
import Kernels.GemmListener.Computes

/-! # What one product writes

The arithmetic alone: from the numbers that a product's unit read, 32 of each of its block's rows and of the pair's columns, to the word that it leaves for a row and a column.
-/

namespace Lachesis.GemmListener.Sums
open Front

/-- A run of `K` slices of `w` bits is the vector cut from the slice that holds them. -/
theorem parts_of {v : Val} {w K r : Nat} {a : Nat → Nat} (hK : 0 < K) (h : ∀ k < K, v.part w (K * r + k) = some (a k)) :
    ∃ y, v.part (K * w) r = some y ∧ (⟨(List.range K).map fun k => bits y (w * k) w, Numerics.operand_length⟩ : { xs : List Nat // xs.length = K }) = ⟨(List.range K).map a, Numerics.operand_length⟩ := by
  have hv := h 0 hK
  cases v <;> try contradiction
  rename_i n
  refine ⟨_, rfl, Subtype.ext (List.map_congr_left fun k hk => ?_)⟩
  rw [List.mem_range] at hk
  have hw : w * k + w ≤ K * w := by
    rw [← Nat.mul_succ, Nat.mul_comm K w]; exact Nat.mul_le_mul_left w hk
  have he := h k hk
  simp only [Val.part, bits, Option.some.injEq] at he ⊢
  rw [bits_mod _ _ _ _ hw, Nat.div_div_eq_div_mul, ← pow_add, show K * w * r + w * k = w * (K * r + k) by ring]
  exact he

variable {s q a : Nat} {acc : Bool}

theorem kind_k : MmaKind.f8f6f4.k = 32 := by decide +kernel
theorem prod_k (s q a acc) : (prodOf s q a acc).kind.k = core.k := kind_k
theorem width_8 : MmaKind.f8f6f4.width 0 = 8 := by decide +kernel

theorem arith_dot (s q a acc) : (prodOf s q a acc).arith Env.b300 = some fun sa sb x y c => Numerics.dot core Numerics.blackwell sa sb ⟨x.1, x.2.trans (prod_k s q a acc)⟩ ⟨y.1, y.2.trans (prod_k s q a acc)⟩ c := by
  have : (prodOf 0 0 0 false).arith Env.b300 = some fun sa sb x y c => Numerics.dot core Numerics.blackwell sa sb ⟨x.1, x.2.trans (prod_k 0 0 0 false)⟩ ⟨y.1, y.2.trans (prod_k 0 0 0 false)⟩ c := by rfl
  exact this

theorem prod_cell {h R m : Nat} (hR : R < 128) (hm : m < 128) : ((prodOf s q a acc).cells 2 h)[128 * R + m]? = some (R, m) := by
  have e : (prodOf s q a acc).cells 2 h = (List.range 128).flatMap fun r => (List.range 128).map fun q => (r, q) := by
    unfold Mma.cells
    have : ∀ l, (prodOf s q a acc).on h l = true := fun l => by
      have e : ∀ n, (List.replicate 8 0).getD n 0 = 0 := fun n => by simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
      unfold Mma.on; rw [show (prodOf s q a acc).masks = List.replicate 8 0 from rfl, e, Nat.zero_testBit]; rfl
    simp only [this, List.filter_true]; rw [show (prodOf s q a acc).m = 256 from rfl, show (prodOf s q a acc).n = 128 from rfl]
  rw [e, range_flatMap_at (n := 128) (fun _ => by simp) hR hm]; simp [hm]

theorem acc_get {c R m : Nat} (hR : R < 128) (hm : m < 128) : (accFp c a)[128 * R + m]? = some (.cell c R (128 * a + m)) := by
  unfold accFp
  rw [List.getElem?_map, range_flatMap_at (n := 128) (fun _ => by simp) hR hm]; simp [hm]

/-- One number of a product, from the parts of what it read. -/
theorem outs_at {x : Mma} (hk : x.kind = .f8f6f4) (hat : x.atype = 0) (hbt : x.btype = 0) (hn : x.n = 128) (hsc : x.scales = none) {f : List Nat → List Nat → (a b : { xs : List Nat // xs.length = x.kind.k }) → Nat → Option Nat} {vs : List Val} {h R m : Nat}
    (hcell : (x.cells 2 h)[128 * R + m]? = some (R, m)) {A B : Val} {xs ys : Nat → Nat} {c : Nat} (hA : vs[0]? = some A) (hB : vs[1 + m / 64]? = some B) (hx : ∀ i < 32, A.part 8 (32 * x.aRow R m 2 + i) = some (xs i)) (hy : ∀ i < 32, B.part 8 (32 * (m % 64) + i) = some (ys i))
    (hC : (if x.accumulate then vs[3]?.bind (·.part 32 (128 * R + m)) else some 0) = some c) :
    (x.outs f vs 2 h)[128 * R + m]? = some (f [] [] ⟨(List.range x.kind.k).map xs, Numerics.operand_length⟩ ⟨(List.range x.kind.k).map ys, Numerics.operand_length⟩ c) := by
  obtain ⟨⟨dt, a_t, b_t, tA, tB, n, m, sat⟩, kind, aT, d, a, b, acc, masks, scales⟩ := x
  simp only at hk hat hbt hn hsc hx hC
  subst hk hat hbt hn hsc
  have hK : (0 : Nat) < MmaKind.f8f6f4.k := by rw [kind_k]; decide
  obtain ⟨ya, hya, ea⟩ := parts_of (K := MmaKind.f8f6f4.k) (w := 8) (r := _) (a := xs) hK (by rw [kind_k]; exact hx)
  obtain ⟨yb, hyb, eb⟩ := parts_of (K := MmaKind.f8f6f4.k) (w := 8) (r := _ % 64) (a := ys) hK (by rw [kind_k]; exact hy)
  unfold Mma.outs
  simp only [List.getElem?_map, List.getElem?_zipIdx, hcell, Option.map_some, Nat.zero_add, width_8, hA, Option.bind_eq_bind, Option.bind_some, show 128 / 2 = 64 from rfl, hya, hB, hyb]
  rw [ea, eb]
  cases acc with
  | false => simp only [Bool.false_eq_true, ↓reduceIte] at hC ⊢; cases hC; rfl
  | true =>
    simp only [↓reduceIte] at hC ⊢
    obtain ⟨V, h1, h2⟩ := Option.bind_eq_some_iff.1 hC
    rw [h1, Option.bind_some, h2]; rfl

/-- A number of the packed words. -/
theorem part_packed {ws : List Nat} {os : List (Option Nat)} {j n : Nat} (hlen : ws.length = os.length) (hz : ∀ p ∈ os.zip ws, p.2 < 2 ^ 32 ∧ p.1.all (· == p.2)) (ho : os[j]? = some (some n)) :
    (Val.num (ws.foldr (fun w acc => w + 2 ^ 32 * acc) 0)).part 32 j = some n := by
  have hb : ∀ w ∈ ws, w < 2 ^ 32 := by
    intro w hw
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hw
    have hi' : i < os.length := hlen ▸ (List.getElem?_eq_some_iff.1 hi).1
    exact (hz (os[i], w) (List.mem_of_getElem? (List.getElem?_zip_eq_some.2 ⟨List.getElem?_eq_getElem hi', hi⟩))).1
  have hj : j < ws.length := hlen.symm ▸ (List.getElem?_eq_some_iff.1 ho).1
  have hw := List.getElem?_eq_getElem hj
  have he := (hz (some n, ws[j]) (List.mem_of_getElem? (List.getElem?_zip_eq_some.2 ⟨ho, hw⟩))).2
  simp only [Option.all_some, beq_iff_eq] at he
  simp only [Val.part, bits_pack ws hb _ _ hw, he]

/-- **One product.** Its unit's reads, by number: the rows, the two blocks' columns, the cells to add to; and its write, the last. Where the numbers of row `R` and column `m` are `xs` and `ys`, and the cell held `c0`, the write holds the sum of `c0` and their 32 products, if there is one. -/
theorem product {c h p0 p1 : Nat} {U : List (Access Loc Nat .unit)} (H : MmaSum c h p0 p1 s a acc q U) :
    ∃ (A B0 B1 : Fp) (vs : List Val) (z : Nat), vs.length = (readList A B0 B1 c a acc).length ∧
      (∀ (i : Nat) fp op, (readList A B0 B1 c a acc)[i]? = some (fp, op) → ∃ v, vs[i]? = some v ∧ U[i]? = some ⟨fp, .read .weak (.feed op) v⟩) ∧ U[vs.length]? = some ⟨accFp c a, .write .weak z⟩ ∧
      (∀ (i : Nat) b, U[i]? = some b → i < vs.length ∧ (∃ op v, b.op = .read .weak (.feed op) v) ∨ i = vs.length) ∧
      (∀ r < 128, ∀ i < 32, A[32 * r + i]? = some (sm c (rowsAt s + Arr.tokens.spot r (32 * q + i) 0))) ∧
      (∀ m < 128, ∀ i < 32, (if m / 64 = 0 then B0 else B1)[32 * (m % 64) + i]? = some (sm (if m / 64 = 0 then p0 else p1) (colsAt s + Arr.weight.spot (m % 64) (32 * q + i) 0))) ∧
      ((∀ l ∈ A, l ∈ by_ c (rowsAt s) 16384) ∧ (∀ l ∈ B0, l ∈ by_ p0 (colsAt s) 8192) ∧ ∀ l ∈ B1, l ∈ by_ p1 (colsAt s) 8192) ∧
      ∀ {R m : Nat}, R < 128 → m < 128 → ∀ {VA VB : Val} {xs ys : Nat → Nat} {c0 z' : Nat}, vs[0]? = some VA → vs[1 + m / 64]? = some VB → (∀ i < 32, VA.part 8 (32 * R + i) = some (xs i)) → (∀ i < 32, VB.part 8 (32 * (m % 64) + i) = some (ys i)) →
        (if acc then vs[3]?.bind (·.part 32 (128 * R + m)) else some 0) = some c0 →
        Numerics.dot core Numerics.blackwell [] [] ⟨(List.range 32).map xs, Numerics.operand_length⟩ ⟨(List.range 32).map ys, Numerics.operand_length⟩ c0 = some z' → (Val.num z).part 32 (128 * R + m) = some z' := by
  obtain ⟨A, B0, B1, vs, ws, f, hf, rfl, hvl, hwl, hz, hm, pA, pB0, pB1⟩ := H
  have hl : (((readList A B0 B1 c a acc).zip vs).map fun ((fp, op), v) => (⟨fp, .read .weak (.feed op) v⟩ : Access Loc Nat .unit)).length = vs.length := by simp [hvl]
  have last : (((readList A B0 B1 c a acc).zip vs).map (fun ((fp, op), v) => (⟨fp, .read .weak (.feed op) v⟩ : Access Loc Nat .unit)) ++ [⟨accFp c a, .write .weak (ws.foldr (fun w acc => w + 2 ^ 32 * acc) 0)⟩])[vs.length]? = some ⟨accFp c a, .write .weak (ws.foldr (fun w acc => w + 2 ^ 32 * acc) 0)⟩ := by
    rw [List.getElem?_append_right hl.le, hl, Nat.sub_self]; rfl
  refine ⟨A, B0, B1, vs, _, hvl, fun i fp op hi => ?_, last, fun i b hb => ?_, pA, fun m hm i hi => ?_, hm, fun {R m} hR hm {VA VB xs ys c0 z'} hA hB hx hy hC hd => ?_⟩
  · have hlt : i < vs.length := hvl ▸ (List.getElem?_eq_some_iff.1 hi).1
    have hv := List.getElem?_eq_getElem hlt
    refine ⟨_, hv, ?_⟩
    rw [List.getElem?_append_left (hlt.trans_eq hl.symm), List.getElem?_map, (List.getElem?_zip_eq_some (z := ((fp, op), vs[i]))).2 ⟨hi, hv⟩]; rfl
  · by_cases hi : i < vs.length
    · rw [List.getElem?_append_left (hi.trans_eq hl.symm)] at hb
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? hb)
      exact .inl ⟨hi, _, _, rfl⟩
    · have := (List.getElem?_eq_some_iff.1 hb).1
      rw [List.length_append, List.length_singleton] at this
      exact .inr (Nat.le_antisymm (Nat.le_of_lt_succ (this.trans_eq (congrArg (· + 1) hl))) (Nat.le_of_not_lt hi))
  · split
    · exact pB0 _ (Nat.mod_lt _ (by decide)) i hi
    · exact pB1 _ (Nat.mod_lt _ (by decide)) i hi
  · refine part_packed hwl hz ?_
    rw [outs_at (x := prodOf s q a acc) rfl rfl rfl rfl rfl (prod_cell hR hm) hA hB hx hy hC]
    obtain rfl := Option.some.inj ((arith_dot s q a acc).symm.trans hf)
    refine congrArg some (Eq.trans ?_ hd)
    refine congrFun (congrArg₂ _ (Subtype.ext ?_) (Subtype.ext ?_)) c0 <;> exact congrArg (fun n => List.map _ (List.range n)) kind_k

end Lachesis.GemmListener.Sums
