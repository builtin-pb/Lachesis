import Kernels.MegaMoeEightGpus.CellsX
import Kernels.MegaMoeEightGpus.DataDef

/-! # One product of the tensor cores: which bytes it takes, and what it makes of them -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Numerics

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {t : Thread k}

/-! ## Lists and slices -/

theorem flat_at {α : Type} {f : Nat → List α} {n j : Nat} (hl : ∀ r, (f r).length = n) : ∀ {m i : Nat}, i < m → j < n → ((List.range m).flatMap f)[n * i + j]? = (f i)[j]? := by
  intro m
  induction m with
  | zero => intro i hi; cases hi
  | succ m ih =>
    intro i hi hj
    have hlen : ((List.range m).flatMap f).length = n * m := by simp [List.length_flatMap, hl, Nat.mul_comm]
    rw [List.range_succ, List.flatMap_append]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
    · have : n * i + n ≤ n * m := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left n h
      rw [List.getElem?_append_left (by omega), ih h hj]
    · rw [List.getElem?_append_right (by omega), hlen, Nat.add_sub_cancel_left]; simp

/-- A run of `K` slices is the vector cut from the slice around them. -/
theorem parts_of {v : Val} {w K r : Nat} {a : Nat → Nat} (hK : 0 < K) (h : ∀ q < K, v.part w (K * r + q) = some (a q)) :
    ∃ y, v.part (K * w) r = some y ∧ (⟨(List.range K).map fun q => bits y (w * q) w, operand_length⟩ : { xs : List Nat // xs.length = K }) = ⟨(List.range K).map a, operand_length⟩ := by
  have hv := h 0 hK
  cases v <;> try contradiction
  rename_i n
  refine ⟨_, rfl, Subtype.ext (List.map_congr_left fun q hq => ?_)⟩
  rw [List.mem_range] at hq
  have hw : w * q + w ≤ K * w := by rw [← Nat.mul_succ, Nat.mul_comm K w]; exact Nat.mul_le_mul_left w hq
  have he := h q hq
  simp only [Val.part, bits, Option.some.injEq] at he ⊢
  rw [bits_mod _ _ _ _ hw, Nat.div_div_eq_div_mul, ← pow_add, show K * w * r + w * q = w * (K * r + q) by ring]
  exact he

/-! ## The sum stays a word -/

theorem round_lt {s q : Int} {r : Nat} (h : roundD false Float.f32 s q = some r) : r < 2 ^ 32 := by
  unfold roundD at h
  simp only at h
  have h1 : ∀ b : Bool, Float.f32.sign b + Float.f32.maxFin < 2 ^ 32 := by decide +kernel
  have h2 : ∀ b : Bool, ∀ x ∈ Float.f32.inf b, x < 2 ^ 32 := by decide +kernel
  have h1 := h1 (decide (s < 0))
  split_ifs at h with h3 h4 h5 h5
  all_goals first
    | exact h2 _ _ h
    | (cases h; omega)
theorem fold_lt {α : Type} {f : Nat → α → Option Nat} (hf : ∀ c x r, f c x = some r → r < 2 ^ 32) : ∀ {l : List α} {c r : Nat}, c < 2 ^ 32 → l.foldlM f c = some r → r < 2 ^ 32
  | [], c, r, hc, h => by simp at h; omega
  | x :: l, c, r, hc, h => by
    rw [List.foldlM_cons] at h
    obtain ⟨c', h1, h2⟩ := Option.bind_eq_some_iff.1 h
    exact fold_lt hf (hf _ _ _ h1) h2
theorem dot_lt {o : Elt} {sa sb : List Nat} {a b : { xs : List Nat // xs.length = 32 }} {c r : Nat} (hc : c < 2 ^ 32) (h : dot (core o) blackwell sa sb a b c = some r) : r < 2 ^ 32 := by
  unfold dot at h
  obtain ⟨ps, -, h⟩ := bind_iff.1 h
  obtain ⟨ts, -, h⟩ := bind_iff.1 h
  refine fold_lt (fun c x r h => ?_) hc h
  obtain ⟨_, -, h⟩ := bind_iff.1 h
  exact round_lt h

/-! ## The product's arithmetic -/

/-- The numbers of a matrix: FP8 of the shared expert, FP4 of the others; the number that says so in the instruction's word, and the bits of each. -/
def eltOf (own : Bool) : Elt := if own then Float.e4m3 else Float.e2m1
def codeOf (own : Bool) : Nat := if own then 0 else 5
def wideA (own : Bool) : Nat := if own then 8 else 4

theorem kind_k : MmaKind.mxf8f6f4.k = 32 := by decide +kernel
theorem mul_k (at' va vx vb n ia ib acc) : (mmaX at' va vx vb n 1 ia ib acc).kind.k = 32 := kind_k
theorem mul_arith (own : Bool) (va vx vb n ia ib acc) : (mmaX (codeOf own) va vx vb n 1 ia ib acc).arith Env.b300 = some fun sa sb x y c => dot (core (eltOf own)) blackwell sa sb ⟨x.1, x.2.trans (mul_k (codeOf own) va vx vb n ia ib acc)⟩ ⟨y.1, y.2.trans (mul_k (codeOf own) va vx vb n ia ib acc)⟩ c := by
  cases own with
  | true =>
    have : (mmaX 0 0 0 0 0 1 0 0 false).arith Env.b300 = some fun sa sb x y c => dot (core Float.e4m3) blackwell sa sb ⟨x.1, x.2.trans (mul_k 0 0 0 0 0 0 0 false)⟩ ⟨y.1, y.2.trans (mul_k 0 0 0 0 0 0 0 false)⟩ c := by rfl
    exact this
  | false =>
    have : (mmaX 5 0 0 0 0 1 0 0 false).arith Env.b300 = some fun sa sb x y c => dot (core Float.e2m1) blackwell sa sb ⟨x.1, x.2.trans (mul_k 5 0 0 0 0 0 0 false)⟩ ⟨y.1, y.2.trans (mul_k 5 0 0 0 0 0 0 false)⟩ c := by rfl
    exact this
theorem width_8 : MmaKind.mxf8f6f4.width 0 = 8 := by decide +kernel
theorem width_a (own : Bool) : MmaKind.mxf8f6f4.width (codeOf own) = wideA own := by cases own <;> decide +kernel
theorem block_1 : MmaKind.mxf8f6f4.k / MmaKind.mxf8f6f4.block.getD 1 = 1 := by decide +kernel
theorem half_m : 256 / 2 = 128 := by decide

theorem mul_cells (at' va vx vb n ia ib acc h) : (mmaX at' va vx vb n 1 ia ib acc).cells 2 h = (List.range 128).flatMap fun r => (List.range n).map fun q => (r, q) := by
  unfold Mma.cells
  have : ∀ l, (mmaX at' va vx vb n 1 ia ib acc).on h l = true := fun l => by simp [Mma.on, mmaX]
  simp only [this, List.filter_true]
  rw [show (mmaX at' va vx vb n 1 ia ib acc).m / 2 = 128 from half_m, show (mmaX at' va vx vb n 1 ia ib acc).n = n from rfl]
theorem mul_cell {at' va vx vb n ia ib h R M : Nat} {acc : Bool} (hR : R < 128) (hM : M < n) : ((mmaX at' va vx vb n 1 ia ib acc).cells 2 h)[n * R + M]? = some (R, M) := by
  rw [mul_cells, flat_at (n := n) (fun _ => by simp) hR hM]; simp [hM]

/-- **One number of a product**, from the parts of what it reads. -/
theorem mul_out {own : Bool} {va vx vb m u h R M : Nat} {acc : Bool} (hm : 0 < m) {vs : List Val} (hR : R < 128) (hM : M < 2 * m) {A B SA SB : Val} {xs ys : Nat → Nat} {c wa wb : Nat}
    (hA : vs[0]? = some A) (hB : vs[1 + M / m]? = some B) (hx : ∀ i < 32, A.part (wideA own) (32 * R + i) = some (xs i)) (hy : ∀ i < 32, B.part 8 (32 * (M % m) + i) = some (ys i))
    (hC : (if acc then vs[3]?.bind (·.part 32 (2 * m * R + M)) else some 0) = some c) (hSA : vs[3 + acc.toNat]? = some SA) (hSB : vs[4 + acc.toNat]? = some SB) (ha : SA.part 32 R = some wa) (hb : SB.part 32 (R / 32 * (2 * m) + M) = some wb)
    {f : List Nat → List Nat → (a b : { xs : List Nat // xs.length = (mmaX (codeOf own) va vx vb (2 * m) 1 u u acc).kind.k }) → Nat → Option Nat} (hf : (mmaX (codeOf own) va vx vb (2 * m) 1 u u acc).arith Env.b300 = some f) :
    ((mmaX (codeOf own) va vx vb (2 * m) 1 u u acc).outs f vs 2 h)[2 * m * R + M]? = some (dot (core (eltOf own)) blackwell [bits wa (8 * u) 8] [bits wb (8 * u) 8] ⟨(List.range 32).map xs, operand_length⟩ ⟨(List.range 32).map ys, operand_length⟩ c) := by
  rw [mul_arith] at hf
  obtain rfl := (Option.some.inj hf).symm
  have hK : (0 : Nat) < MmaKind.mxf8f6f4.k := by rw [kind_k]; decide
  obtain ⟨ya, hya, ea⟩ := parts_of (K := MmaKind.mxf8f6f4.k) (w := wideA own) (r := R) (a := xs) hK (by rw [kind_k]; exact hx)
  obtain ⟨yb, hyb, eb⟩ := parts_of (K := MmaKind.mxf8f6f4.k) (w := 8) (r := M % m) (a := ys) hK (by rw [kind_k]; exact hy)
  have hcols : 2 * m / 2 = m := by omega
  have hcell := mul_cell (at' := codeOf own) (va := va) (vx := vx) (vb := vb) (n := 2 * m) (ia := u) (ib := u) (h := h) (acc := acc) hR hM
  unfold Mma.outs
  simp only [List.getElem?_map, List.getElem?_zipIdx, hcell, Option.map_some, Nat.zero_add]
  dsimp only [mmaX]
  simp only [Mma.aRow, Bool.false_and, Bool.false_eq_true, ite_false, width_8, width_a, block_1, hcols, hA, Option.bind_eq_bind, Option.bind_some, hya, show ∀ q, 1 + 2 + q + 0 = 3 + q from fun q => by omega, show ∀ q, 1 + 2 + q + 1 = 4 + q from fun q => by omega, hB, hyb, hSA, hSB, ha, hb, Option.map_some, Option.getD_some, show List.range 1 = [0] from rfl, List.map_cons, List.map_nil, Nat.add_zero]
  have e1 := congrArg Subtype.val ea
  have e2 := congrArg Subtype.val eb
  simp only at e1 e2
  rw [kind_k] at e1 e2
  have fin : ∀ c', dot (core (eltOf own)) blackwell [bits wa (8 * u) 8] [bits wb (8 * u) 8] ⟨(List.range MmaKind.mxf8f6f4.k).map fun q => bits ya (wideA own * q) (wideA own), operand_length.trans kind_k⟩ ⟨(List.range MmaKind.mxf8f6f4.k).map fun q => bits yb (8 * q) 8, operand_length.trans kind_k⟩ c' =
      dot (core (eltOf own)) blackwell [bits wa (8 * u) 8] [bits wb (8 * u) 8] ⟨(List.range 32).map xs, operand_length⟩ ⟨(List.range 32).map ys, operand_length⟩ c' := fun c' => by
    congr 1 <;> exact Subtype.ext (by simp only [kind_k]; first | exact e1 | exact e2)
  cases acc with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, Option.bind_some] at hC ⊢; cases hC; exact congrArg some (fin 0)
  | true =>
    simp only [↓reduceIte] at hC ⊢
    obtain ⟨V, h1, h2⟩ := Option.bind_eq_some_iff.1 hC
    rw [h1, Option.bind_some, h2]; exact congrArg some (fin c)

/-- A word of the packed result is the number that the arithmetic says. -/
theorem part_packed {ws : List Nat} {os : List (Option Nat)} {g : Nat → Nat} {j n : Nat} (hw : ws = os.zipIdx.map fun (e, i) => e.getD (g i) % 2 ^ 32) (ho : os[j]? = some (some n)) (hn : n < 2 ^ 32) :
    (Val.num (ws.foldr (fun w acc => w + 2 ^ 32 * acc) 0)).part 32 j = some n := by
  have hj : ws[j]? = some n := by
    rw [hw]; simp only [List.getElem?_map, List.getElem?_zipIdx, ho, Option.map_some, Option.getD_some]; rw [Nat.mod_eq_of_lt hn]
  have hb : ∀ w ∈ ws, w < 2 ^ 32 := fun w h => by
    rw [hw] at h; obtain ⟨⟨_, _⟩, -, rfl⟩ := List.mem_map.1 h; exact Nat.mod_lt _ (by decide)
  simp only [Val.part, bits_pack ws hb _ _ hj]
end Lachesis.MegaMoeEightGpus
