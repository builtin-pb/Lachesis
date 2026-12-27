import Kernels.FA4Causal.Reckon
import Kernels.FA4Causal.HangTime
import Kernels.FA4Causal.Alloc

/-! # What one product of the tensor cores writes, cell by cell -/

namespace Lachesis.FA4Causal
open Front Flow Exec

/-- Slice `i` of `w` bits of a number. -/
abbrev cut (w N i : Nat) : Nat := N / 2 ^ (w * i) % 2 ^ w

theorem cut_cut (N i b : Nat) (hb : b < 2) : cut 16 N (2 * i + b) = bits (cut 32 N i) (16 * b) 16 := by
  unfold cut bits
  rw [bits_mod _ _ _ _ (by omega), Nat.div_div_eq_div_mul, ← pow_add]
  congr 3; omega

theorem range_flatMap_at {α : Type} {f : Nat → List α} {m n i j : Nat} (hl : ∀ r, (f r).length = n) (hi : i < m) (hj : j < n) : ((List.range m).flatMap f)[n * i + j]? = (f i)[j]? := by
  rw [List.flatMap_def, flatten_getElem? _ hj, List.getElem?_map, List.getElem?_range hi]
  · rfl
  · rintro _ h
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp h
    exact hl r

/-- Words packed in one number. -/
theorem part_packed {ws : List Nat} {os : List (Option Nat)} {j n : Nat} (hlen : ws.length = os.length) (hz : ∀ p ∈ os.zip ws, p.2 < 2 ^ 32 ∧ p.1.all (· == p.2)) (ho : os[j]? = some (some n)) : cut 32 (ws.foldr (fun w acc => w + 2 ^ 32 * acc) 0) j = n := by
  have hb : ∀ w ∈ ws, w < 2 ^ 32 := by
    intro w hw
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hw
    have hi' : i < os.length := hlen ▸ (List.getElem?_eq_some_iff.1 hi).1
    exact (hz (os[i], w) (List.mem_of_getElem? (List.getElem?_zip_eq_some.2 ⟨List.getElem?_eq_getElem hi', hi⟩))).1
  have hj : j < ws.length := hlen.symm ▸ (List.getElem?_eq_some_iff.1 ho).1
  have hw := List.getElem?_eq_getElem hj
  have he := (hz (some n, ws[j]) (List.mem_of_getElem? (List.getElem?_zip_eq_some.2 ⟨ho, hw⟩))).2
  simp only [Option.all_some, beq_iff_eq] at he
  rw [he]; exact bits_pack ws hb _ _ hw

theorem prod_cells {tm ac : Bool} {R M : Nat} (hR : R < 128) (hM : M < 128) : ((prodOf tm ac).cells 1 0)[128 * R + M]? = some (R, M) := by
  have e : (prodOf tm ac).cells 1 0 = (List.range 128).flatMap fun r => (List.range 128).map fun q => (r, q) := by
    unfold Mma.cells
    have : ∀ l, (prodOf tm ac).on 0 l = true := fun l => by simp [Mma.on, prodOf]
    simp only [this, List.filter_true, Nat.div_one]; rfl
  rw [e, range_flatMap_at (n := 128) (fun _ => by simp) hR hM]; simp [hM]

theorem kind_k : MmaKind.f16.k = 16 := by decide +kernel
theorem kind_w : MmaKind.f16.width 1 = 16 := by decide +kernel
theorem prod_k (tm ac : Bool) : (prodOf tm ac).kind.k = tcKey.k := kind_k
theorem prod_arith (tm ac : Bool) : (prodOf tm ac).arith Env.b300 = some fun sa sb x y c => Numerics.dot tcKey Numerics.blackwell sa sb ⟨x.1, x.2.trans (prod_k tm ac)⟩ ⟨y.1, y.2.trans (prod_k tm ac)⟩ c := by
  have : (prodOf false false).arith Env.b300 = some fun sa sb x y c => Numerics.dot tcKey Numerics.blackwell sa sb ⟨x.1, x.2.trans (prod_k false false)⟩ ⟨y.1, y.2.trans (prod_k false false)⟩ c := by rfl
  exact this

theorem cut_cut' {N i b : Nat} (hb : b < 16) : bits (bits N (16 * 16 * i) (16 * 16)) (16 * b) 16 = cut 16 N (16 * i + b) := by
  unfold cut bits
  rw [bits_mod _ _ _ _ (by omega), Nat.div_div_eq_div_mul, ← pow_add]
  congr 3; omega

/-- One element of a product without scales, from its reads. -/
theorem outs_plain {x : Mma} (hm : x.m = 128) (hk : x.kind = .f16) (hat : x.atype = 1) (hbt : x.btype = 1) (hn : x.n = 128) (hsc : x.scales = none) {f : List Nat → List Nat → (a b : { xs : List Nat // xs.length = x.kind.k }) → Nat → Option Nat} {A B C R M : Nat} (hM : M < 128)
    (hcell : (x.cells 1 0)[128 * R + M]? = some (R, M)) :
    (x.outs f ([.num A, .num B] ++ if x.accumulate then [.num C] else []) 1 0)[128 * R + M]? = some (f [] [] ⟨(List.range x.kind.k).map fun i => cut 16 A (16 * R + i), Numerics.operand_length⟩ ⟨(List.range x.kind.k).map fun i => cut 16 B (16 * M + i), Numerics.operand_length⟩ (if x.accumulate then cut 32 C (128 * R + M) else 0)) := by
  obtain ⟨⟨dt, a_t, b_t, tA, tB, n, m, sat⟩, kind, aT, d, a, b, acc, masks, scales⟩ := x
  simp only at hm hk hat hbt hn hsc
  subst hm hk hat hbt hn hsc
  have hK : MmaKind.f16.k = 16 := kind_k
  have e (N i : Nat) : (List.range MmaKind.f16.k).map (fun j => bits (bits N (MmaKind.f16.k * 16 * i) (MmaKind.f16.k * 16)) (16 * j) 16) = (List.range MmaKind.f16.k).map fun j => cut 16 N (16 * i + j) := by
    refine List.map_congr_left fun j hj => ?_
    rw [hK] at hj ⊢; exact cut_cut' (List.mem_range.1 hj)
  unfold Mma.outs
  simp only [List.getElem?_map, List.getElem?_zipIdx, hcell, Option.map_some, Nat.zero_add, kind_w, Nat.div_one, Nat.div_eq_of_lt hM, Nat.mod_eq_of_lt hM]
  cases acc <;> simp [Val.part, e, Mma.aRow, Mma.dAt, Mma.splitD, Mma.dRow] <;> rfl

/-- **A product's cell**: what it added to, and sixteen products. -/
theorem product_dots {tm ac : Bool} {f : _} (hf : (prodOf tm ac).arith Env.b300 = some f) {A B C : Nat} {ws : List Nat} (hl : ws.length = 128 * 128)
    (h : let outs := (prodOf tm ac).outs f ([.num A, .num B] ++ if ac then [.num C] else []) 1 0; outs.length = 128 * 128 ∧ ∀ p ∈ outs.zip ws, p.2 < 2 ^ 32 ∧ p.1.all (· == p.2)) {R M : Nat} (hR : R < 128) (hM : M < 128) :
    Dots (fun i => cut 16 A (16 * R + i)) (fun i => cut 16 B (16 * M + i)) (if ac then cut 32 C (128 * R + M) else 0) (cut 32 (ws.foldr (fun w acc => w + 2 ^ 32 * acc) 0) (128 * R + M)) := by
  intro v hv
  refine part_packed (hl.trans h.1.symm) h.2 ?_
  have h2 := outs_plain (x := prodOf tm ac) rfl rfl rfl rfl rfl rfl (f := f) (A := A) (B := B) (C := C) hM (prod_cells hR hM)
  have hf' := (prod_arith tm ac).symm.trans hf
  obtain rfl := Option.some.inj hf'
  refine h2.trans (congrArg some ?_)
  rw [← hv]
  have hk : (prodOf tm ac).kind.k = 16 := kind_k
  dsimp only
  congr 1
  · exact Subtype.ext (by dsimp only; rw [hk])
  · exact Subtype.ext (by dsimp only; rw [hk])
end Lachesis.FA4Causal
