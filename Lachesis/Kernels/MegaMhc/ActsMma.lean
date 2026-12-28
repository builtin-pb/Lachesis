import Kernels.MegaMhc.ActsCopy
import Kernels.MegaMhc.Row

/-!
# What a product records

Each product takes 64 rows of eight numbers in Tensor Memory and 24 rows of eight numbers of Fn in shared memory, and puts 24 sums for each of its rows, which it may add to those that are there. The rows are those of the lanes `rowAt`, the first 16 of each warp's, from the lane `l`. -/

namespace Lachesis.MegaMhc
open Front Flow

set_option maxRecDepth 100000

/-- The lane, past the first, of a product's row. -/
def rowAt (r : Nat) : Nat := 32 * (r / 16) + r % 16
/-- The numbers of a product's rows: `n` columns from `c`. -/
def rowsOf (k : Job) (c l b n : Nat) : List Loc := (List.range (n * 64)).map fun v => cl k c (l + rowAt (v / n)) (b + v % n)
/-- The product of the matrix unit: A from column `ca`, D from `cd`, B's descriptor `d`. -/
def product (l ca cd d : Nat) (acc : Bool) : Mma :=
  { dtype := 1, atype := 2, btype := 2, transA := false, transB := false, n := 24, m := 64, sat := false, kind := .tf32, aTmem := true,
    d := 2 ^ 16 * l + cd, a := 2 ^ 16 * l + ca, b := d, accumulate := acc, masks := [0, 0, 0, 0] }

theorem tf32_k : MmaKind.tf32.k = 8 := by decide +kernel
theorem product_k (l ca cd d : Nat) (acc : Bool) : (product l ca cd d acc).kind.k = 8 := tf32_k
theorem product_arith (l ca cd d : Nat) (acc : Bool) : (product l ca cd d acc).arith Env.b300 = some fun sa sb x y c => Numerics.dot core Numerics.blackwell sa sb ⟨x.1, x.2.trans tf32_k⟩ ⟨y.1, y.2.trans tf32_k⟩ c := by
  have : (product 0 0 0 0 false).arith Env.b300 = some fun sa sb x y c => Numerics.dot core Numerics.blackwell sa sb ⟨x.1, x.2.trans tf32_k⟩ ⟨y.1, y.2.trans tf32_k⟩ c := by rfl
  exact this
theorem product_cells (l ca cd d : Nat) (acc : Bool) : (product l ca cd d acc).cells = (List.range 1536).map fun v => (v / 24, v % 24) := by
  have hon : ∀ q, (product l ca cd d acc).on 0 q = true := fun q => by
    have : ∀ n, [0, 0, 0, 0].getD n 0 = 0 := fun n => by rcases n with _ | _ | _ | _ | n <;> simp
    simp only [Mma.on, product, this, Nat.zero_testBit, Bool.not_false]
  unfold Mma.cells
  simp only [hon, List.filter_true]
  rw [show (product l ca cd d acc).m / 1 = 64 from by norm_num [product], show (product l ca cd d acc).n = 24 from rfl]
  exact range_flat (fun r n => (r, n)) (B := 24) (by norm_num) 64

/-- Eight words that a value holds, as the arithmetic takes them. -/
theorem words_of {v : Val} {r : Nat} {a : Nat → Nat} (h : ∀ q < 8, v.part 32 (8 * r + q) = some (a q)) : ∃ y, v.part 256 r = some y ∧ (List.range 8).map (fun q => bits y (32 * q) 32) = (List.range 8).map a := by
  have hv := h 0 (by norm_num)
  cases v <;> try contradiction
  rename_i n
  refine ⟨_, rfl, List.map_congr_left fun q hq => ?_⟩
  rw [List.mem_range] at hq
  have he := h q hq
  simp only [Val.part, bits, Option.some.injEq] at he ⊢
  rw [bits_mod _ _ _ _ (by omega), Nat.div_div_eq_div_mul, ← pow_add, show 256 * r + 32 * q = 32 * (8 * r + q) by omega]
  exact he

/-- **One sum of a product.** -/
theorem product_out {l ca cd d R M c : Nat} {acc : Bool} (hR : R < 64) (hM : M < 24) {u : Nat → Val} {n : Nat} (hn : n = 2 + acc.toNat) {xs ys : Nat → Nat} (hx : ∀ i < 8, (u 0).part 32 (8 * R + i) = some (xs i)) (hy : ∀ i < 8, (u 1).part 32 (8 * M + i) = some (ys i))
    (hc : (if acc then (u 2).part 32 (24 * R + M) else some 0) = some c) {f} (hf : (product l ca cd d acc).arith Env.b300 = some f) :
    ((product l ca cd d acc).outs f ((List.range n).map u))[24 * R + M]? = some (Numerics.dot core Numerics.blackwell [] [] ⟨(List.range 8).map xs, Numerics.operand_length⟩ ⟨(List.range 8).map ys, Numerics.operand_length⟩ c) := by
  rw [product_arith] at hf
  obtain rfl := (Option.some.inj hf).symm
  obtain ⟨ya, h1, h2⟩ := words_of hx
  obtain ⟨yb, h3, h4⟩ := words_of hy
  have hw : (product l ca cd d acc).kind.width (product l ca cd d acc).atype = 32 := rfl
  have hw' : (product l ca cd d acc).kind.width (product l ca cd d acc).btype = 32 := rfl
  have hs : (product l ca cd d acc).scales = none := rfl
  have hi : (product l ca cd d acc).aRow R M 1 = R := rfl
  have e0 : Option.map u (List.range n)[0]? = some (u 0) := by rw [List.getElem?_range (by omega)]; rfl
  have e1 : Option.map u (List.range n)[1]? = some (u 1) := by rw [List.getElem?_range (by omega)]; rfl
  have hq : (24 * R + M) / 24 = R ∧ (24 * R + M) % 24 = M := by omega
  unfold Mma.outs
  simp only [List.getElem?_map, List.getElem?_zipIdx, product_cells, List.getElem?_range (show 24 * R + M < 1536 by omega), Option.map_some, Nat.zero_add, hq, hw, hw', hs, hi, product_k]
  have hn1 : (product l ca cd d acc).n / 1 = 24 := by norm_num [product]
  rw [hn1, Nat.div_eq_of_lt hM, Nat.mod_eq_of_lt hM]
  simp only [Nat.add_zero, e0, e1, Option.bind_eq_bind, Option.bind_some, h1, h3, show 8 * 32 = 256 from rfl]
  have fin : ∀ {a b : List Nat} (h5 : a.length = 8) (h6 : b.length = 8) (c : Nat), a = (List.range 8).map xs → b = (List.range 8).map ys →
      Numerics.dot core Numerics.blackwell [] [] ⟨a, h5⟩ ⟨b, h6⟩ c = Numerics.dot core Numerics.blackwell [] [] ⟨(List.range 8).map xs, Numerics.operand_length⟩ ⟨(List.range 8).map ys, Numerics.operand_length⟩ c := by
    rintro a b h5 h6 c rfl rfl; rfl
  have ha : (product l ca cd d acc).accumulate = acc := rfl
  rw [ha]
  cases acc with
  | false =>
    simp only [Bool.false_eq_true, ite_false, Option.some.injEq] at hc; subst hc
    exact congrArg some (fin _ _ _ h2 h4)
  | true =>
    have e2 : Option.map u (List.range n)[1 + 1]? = some (u 2) := by rw [List.getElem?_range (by simp at hn; omega)]; rfl
    simp only [ite_true] at hc
    rw [e2, Option.bind_some, ite_eq_left rfl, hc]
    exact congrArg some (fin _ _ _ h2 h4)

theorem xor_four {a b y : Nat} (ha : a % 4 = 0) (hy : y % 4 = 0) (hb : b < 4) : (a ^^^ y) + b = (a + b) ^^^ y := by
  have h1 : ((a + b) ^^^ y) / 2 ^ 2 = (a + b) / 2 ^ 2 ^^^ y / 2 ^ 2 := Nat.xor_div_two_pow
  have h2 : ((a + b) ^^^ y) % 2 ^ 2 = (a + b) % 2 ^ 2 ^^^ y % 2 ^ 2 := Nat.xor_mod_two_pow
  have h3 : (a ^^^ y) / 2 ^ 2 = a / 2 ^ 2 ^^^ y / 2 ^ 2 := Nat.xor_div_two_pow
  have h4 : (a ^^^ y) % 2 ^ 2 = a % 2 ^ 2 ^^^ y % 2 ^ 2 := Nat.xor_mod_two_pow
  rw [show (a + b) / 2 ^ 2 = a / 2 ^ 2 by omega] at h1
  rw [show (a + b) % 2 ^ 2 = b by omega, show y % 2 ^ 2 = 0 by omega, Nat.xor_zero] at h2
  rw [show a % 2 ^ 2 = 0 by omega, show y % 2 ^ 2 = 0 by omega, Nat.xor_zero] at h4
  rw [← h3] at h1
  omega

/-- The descriptor of B's rows from address `16 * n`. -/
theorem desc_is {n : Nat} (hn : n < 16384) : Desc.of (4611756662049472512 + n) = some ⟨16 * n, 0, 1024, 0, 128⟩ := by
  have b1 : bits (4611756662049472512 + n) 14 2 = 0 := by norm_num [bits]; omega
  have b2 : bits (4611756662049472512 + n) 30 2 = 0 := by norm_num [bits]; omega
  have b3 : bits (4611756662049472512 + n) 46 3 = 1 := by norm_num [bits]; omega
  have b4 : bits (4611756662049472512 + n) 52 9 = 0 := by norm_num [bits]; omega
  have b5 : bits (4611756662049472512 + n) 61 3 = 2 := by norm_num [bits]; omega
  have b6 : bits (4611756662049472512 + n) 0 14 = n := by norm_num [bits]; omega
  have b7 : bits (4611756662049472512 + n) 16 14 = 0 := by norm_num [bits]; omega
  have b8 : bits (4611756662049472512 + n) 32 14 = 64 := by norm_num [bits]; omega
  have b9 : bits (4611756662049472512 + n) 49 3 = 0 := by norm_num [bits]; omega
  simp only [Desc.of, b1, b2, b3, b4, b5, b6, b7, b8, b9]; rfl

section
variable {k : Job} (h : Setup k) {t : Thread k} {s s' : State} {r : StepOut Loc}
include h

/-- The cells of a product's rows. -/
theorem Setup.rows_at {l b v j : Nat} (hl : l ≤ 16) (hv : v < 64) (hj : b + j < 512) : (env k t).locate (.sp .tmem) 1 (tmemAt (2 ^ 16 * l + b) (rowAt v) j) = some (cl k t.1 (l + rowAt v) (b + j)) := by
  rw [show tmemAt (2 ^ 16 * l + b) (rowAt v) j = tmemAt b (l + rowAt v) j by unfold tmemAt; congr 1; ring]
  exact h.cell_at (by unfold rowAt; omega) hj

/-- The bytes of B's rows: those of a box of Fn that was put at `o`, from its byte `x`. -/
theorem Setup.fn_bytes {o x : Nat} (ho : o % 128 = 0) (hx : x % 32 = 0) (hs : o + x + 2976 ≤ smBytes) {m v : Nat} (hm : m < 24) (hv : v < 32) :
    (env k t).locate (.sp .shared) 1 ((env k t).window + (⟨16 * ((1024 + o + x) / 16), 0, 1024, 0, 128⟩ : Desc).address false 4 m (v / 4) + v % 4) = some (sm k t.1 (put .fn o (x + 128 * m + v))) := by
  have e : (env k t).window + (⟨16 * ((1024 + o + x) / 16), 0, 1024, 0, 128⟩ : Desc).address false 4 m (v / 4) + v % 4 = 1024 + put .fn o (x + 128 * m + v) := by
    rw [h.window, Nat.zero_add]
    simp only [Desc.address, Bool.false_eq_true, ite_false, show ¬ (128 : Nat) = 0 by norm_num, put, Buf.mix, show 128 / 16 = 8 from rfl]
    rw [xor_four (by omega) (by omega) (Nat.mod_lt _ (by norm_num)), show 16 * ((1024 + o + x) / 16) + 1024 * (m / 8) + 128 * (m % 8) + 4 * (v / 4) + v % 4 = 1024 + o + (x + 128 * m + v) by omega,
      show 16 * (((16 * ((1024 + o + x) / 16) + 1024 * (m / 8) + 128 * (m % 8) + 4 * (v / 4)) / 128 + 8 - 0) % 8) = (o + (x + 128 * m + v)) / 128 % 8 * 16 by omega,
      xor_low (by omega), xor_low (x := x + 128 * m + v) (by omega), show (1024 + o + (x + 128 * m + v)) % 128 = (x + 128 * m + v) % 128 by omega]
    omega
  obtain ⟨w, h1, h2⟩ := put_near (b := .fn) (o := o) (u := x + 128 * m + v)
  rw [e]
  exact h.shared t (.inl rfl) (by simp only [smBytes] at *; omega) (Nat.mod_one _) (Nat.mod_one _)

omit h in
theorem rows_ne {c l b n : Nat} (hn : 0 < n) : rowsOf k c l b n ≠ [] := fun h0 => by have := congrArg List.length h0; simp only [rowsOf, List.length_map, List.length_range, List.length_nil] at this; omega
/-- What a product reads and where it puts its sums. -/
theorem Setup.product_cells {l ca cd d : Nat} {acc : Bool} (hl : l = 0 ∨ l = 16) (hcd : cd + 24 ≤ 512) : (env k t).mmaCells (product l ca cd d acc) = some (rowsOf k t.1 l cd 24) := by
  unfold Env.mmaCells rowsOf
  rw [MegaMhc.product_cells, List.mapM_map]
  refine Front.mapM_some fun v hv => ?_
  rw [List.mem_range] at hv
  have := h.rows_at (t := t) (l := l) (b := cd) (v := v / 24) (j := v % 24) (by omega) (by omega) (by omega)
  exact (congrArg (Option.bind · some) this).trans rfl
theorem Setup.product_reads {l ca cd o x : Nat} {acc : Bool} (hl : l = 0 ∨ l = 16) (hca : ca + 8 ≤ 512) (hcd : cd + 24 ≤ 512) (ho : o % 128 = 0) (hx : x % 32 = 0) (hs : o + x + 2976 ≤ smBytes) :
    (env k t).mmaReads (product l ca cd (4611756662049472512 + (1024 + o + x) / 16) acc) = some ([(rowsOf k t.1 l ca 8, .tmem), ((List.range 768).map fun v => sm k t.1 (put .fn o (x + 128 * (v / 32) + v % 32)), .src)] ++ if acc then [(rowsOf k t.1 l cd 24, .acc)] else []) := by
  generalize hd : 4611756662049472512 + (1024 + o + x) / 16 = d
  have hc := h.product_cells (t := t) (ca := ca) (cd := cd) (d := d) (acc := acc) hl hcd
  have hid : ∀ l : List Loc, l.mapM some = some l := fun l => by simpa using Front.mapM_some (f := some) (g := id) (l := l) fun _ _ => rfl
  have hA : (((((List.range 64).map (product l ca cd d acc).dRow).flatMap fun r => (List.range 8).map (tmemAt (product l ca cd d acc).a r)).mapM ((env k t).locate (.sp .tmem) 1)).bind fun y => y.mapM some) = some (rowsOf k t.1 l ca 8) := by
    rw [List.flatMap_map, range_flat (fun r => tmemAt (product l ca cd d acc).a ((product l ca cd d acc).dRow r)) (B := 8) (by norm_num), List.mapM_map,
      Front.mapM_some (g := fun v => cl k t.1 (l + rowAt (v / 8)) (ca + v % 8)) fun v hv => ?_, Option.bind_some, hid]
    · rfl
    · rw [List.mem_range] at hv
      exact h.rows_at (by omega) (by omega) (by omega)
  have hB : ((List.range 24).flatMap fun r => ((List.range 8).filter fun e => e * 4 % 16 * 32 < 16 * 32).flatMap fun e => (List.range 4).map fun j => (env k t).window + (⟨16 * ((1024 + o + x) / 16), 0, 1024, 0, 128⟩ : Desc).address false 4 r e + j).mapM ((env k t).locate (.sp .shared) 1) =
      some ((List.range 768).map fun v => sm k t.1 (put .fn o (x + 128 * (v / 32) + v % 32))) := by
    rw [show ((List.range 8).filter fun e => e * 4 % 16 * 32 < 16 * 32) = List.range 8 from by decide]
    simp only [range_flat (fun e j => (env k t).window + (⟨16 * ((1024 + o + x) / 16), 0, 1024, 0, 128⟩ : Desc).address false 4 _ e + j) (B := 4) (by norm_num) 8]
    rw [range_flat (fun r v => (env k t).window + (⟨16 * ((1024 + o + x) / 16), 0, 1024, 0, 128⟩ : Desc).address false 4 r (v / 4) + v % 4) (B := 4 * 8) (by norm_num) 24, List.mapM_map]
    refine Front.mapM_some fun v hv => ?_
    rw [List.mem_range] at hv
    exact h.fn_bytes ho hx hs (by omega) (by omega)
  have hD : Desc.of d = some ⟨16 * ((1024 + o + x) / 16), 0, 1024, 0, 128⟩ := by rw [← hd]; exact desc_is (by simp only [smBytes] at hs; omega)
  have p1 : (product l ca cd d acc).aTmem = true := rfl
  have p2 : (product l ca cd d acc).splitD 1 = false := rfl
  have p3 : (product l ca cd d acc).m / 1 = 64 := by norm_num [product]
  have p4 : (product l ca cd d acc).n / 1 = 24 := by norm_num [product]
  have p5 : (product l ca cd d acc).kind.bytes = 4 := (by decide +kernel : MmaKind.tf32.bytes = 4)
  have p6 : (product l ca cd d acc).kind.bits = 32 := rfl
  have p7 : (product l ca cd d acc).kind.width (product l ca cd d acc).btype = 32 := rfl
  have p8 : (product l ca cd d acc).transB = false := rfl
  have p9 : (product l ca cd d acc).scales = none := rfl
  have p10 : (product l ca cd d acc).b = d := rfl
  have p11 : (product l ca cd d acc).accumulate = acc := rfl
  have hne : rowsOf k t.1 l cd 24 ≠ [] := rows_ne (by norm_num)
  unfold Env.mmaReads
  simp only [List.length_singleton, List.getElem?_cons_zero, Option.bind_eq_bind, Option.bind_some, Option.pure_def, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, product_k, hD, ite_true, Bool.false_eq_true, ite_false, hA, List.mapM_cons, List.mapM_nil, Side.own,
    show 8 * 32 / 8 / 4 = 8 from rfl, hB, Option.map_some, List.append_nil]
  cases acc <;> simp [hc, hne]

/-- **The product**: 64 rows of A by 24 of B, where B's rows are those of a box of Fn that was put at `o`, from its byte `x`. -/
theorem At.mma {l ca cd o x en : Nat} {d a b i : Src Nat} {ms : List (Src Nat)} {e : Src Nat}
    (A : At (env k t) s (.mma .tf32 d 0 a (some 0) b i ms none e) ((2 ^ 16 * l + cd) :: (2 ^ 16 * l + ca) :: (4611756662049472512 + (1024 + o + x) / 16) :: 67504400 :: en :: [0, 0, 0, 0]) r s')
    (hl : l = 0 ∨ l = 16) (hca : ca + 8 ≤ 512) (hcd : cd + 24 ≤ 512) (ho : o % 128 = 0) (hx : x % 32 = 0) (hs : o + x + 2976 ≤ smBytes) :
    ∃ (u : Nat → Val) (V : Nat), r = ⟨[[.issue (.mma (2 ^ 16 * l + cd) (64, 24) false)]],
        [[⟨rowsOf k t.1 l ca 8, .read .weak (.feed .tmem) (u 0)⟩, ⟨(List.range 768).map fun v => sm k t.1 (put .fn o (x + 128 * (v / 32) + v % 32)), .read .weak (.feed .src) (u 1)⟩] ++
          (if en = 0 then [] else [⟨rowsOf k t.1 l cd 24, .read .weak (.feed .acc) (u 2)⟩]) ++ [⟨rowsOf k t.1 l cd 24, .write .weak V⟩]]⟩ ∧
      ∀ R < 64, ∀ M < 24, ∃ z < 2 ^ 32, (Val.num V).part 32 (24 * R + M) = some z ∧ ∀ (xs ys : Nat → Nat) (c : Nat), (∀ i < 8, (u 0).part 32 (8 * R + i) = some (xs i)) → (∀ i < 8, (u 1).part 32 (8 * M + i) = some (ys i)) →
        (if en = 0 then some 0 else (u 2).part 32 (24 * R + M)) = some c →
          ∀ y, Numerics.dot core Numerics.blackwell [] [] ⟨(List.range 8).map xs, Numerics.operand_length⟩ ⟨(List.range 8).map ys, Numerics.operand_length⟩ c = some y → z = y := by
  obtain ⟨h1, hv⟩ := vals_cons.1 A.args
  obtain ⟨h2, hv⟩ := vals_cons.1 hv
  obtain ⟨h3, hv⟩ := vals_cons.1 hv
  obtain ⟨h4, hv⟩ := vals_cons.1 hv
  obtain ⟨h5, hv⟩ := vals_cons.1 hv
  replace hv : ms.mapM (s.val (env k t)) = some [0, 0, 0, 0] := by simpa using hv
  have hl' : l ≤ 16 := by omega
  have t1 : ∀ c < 512, tmemAt (2 ^ 16 * l + c) 0 0 = 2 ^ 16 * l + c := fun c hc => by unfold tmemAt; omega
  have hX : (env k t).mmaOf s .tf32 d 0 a (some 0) b i ms none e = some (product l ca cd (4611756662049472512 + (1024 + o + x) / 16) (en != 0)) := by
    simp only [Env.mmaOf, h1, h2, h3, h4, h5, hv, Option.bind_eq_bind, Option.bind_some, Option.pure_def, t1 ca (by omega), t1 cd (by omega)]
    rfl
  have hok : (product l ca cd (4611756662049472512 + (1024 + o + x) / 16) (en != 0)).ok = true := by
    have c1 : ∀ c < 512, tmemLane (2 ^ 16 * l + c) = l ∧ tmemCol (2 ^ 16 * l + c) = c := fun c hc => by unfold tmemLane tmemCol; omega
    have b1 : MmaKind.tf32.bits = 32 := rfl
    have b2 : MmaKind.tf32.block = none := rfl
    simp only [Mma.ok, product, Mma.splitD, c1 ca (by omega), c1 cd (by omega), b1, b2]
    have : tmemCols = 512 := rfl
    rcases hl with rfl | rfl <;> simp <;> omega
  have hrd := h.product_reads (t := t) (acc := en != 0) hl hca hcd ho hx hs
  have hds := h.product_cells (t := t) (ca := ca) (d := 4611756662049472512 + (1024 + o + x) / 16) (acc := en != 0) hl hcd
  have hne : rowsOf k t.1 l cd 24 ≠ [] := rows_ne (by norm_num)
  have hf := product_arith l ca cd (4611756662049472512 + (1024 + o + x) / 16) (en != 0)
  rw [← h.arch t] at hf
  obtain ⟨told, pick, rfl, -⟩ := A.of (fun told pick => mmaStep_some (h.pair t) hX hok hf hrd hds told pick)
  rw [h.arch t] at hf
  rw [show (rowsOf k t.1 l cd 24).isEmpty = false by simpa using hne]
  generalize hos : (product l ca cd (4611756662049472512 + (1024 + o + x) / 16) (en != 0)).outs _ _ = os
  generalize hws : (os.zipIdx.map fun (e, i) => e.getD (pick.num (Nat.pair 0 i)) % 2 ^ 32) = ws
  refine ⟨told.unit 0, ws.foldr (fun w acc => w + 2 ^ 32 * acc) 0, ?_, fun R hR M hM => ?_⟩
  · by_cases h0 : en = 0
    · subst h0; rfl
    · have : (en != 0) = true := by simpa using h0
      simp only [this, h0, ite_true, ite_false]; rfl
  · have hlen : 24 * R + M < os.length := by
      rw [← hos, Mma.outs]
      simp only [List.length_map, List.length_zipIdx, MegaMhc.product_cells, List.length_range]; omega
    have hw : ws[24 * R + M]? = some (os[24 * R + M].getD (pick.num (Nat.pair 0 (24 * R + M))) % 2 ^ 32) := by
      rw [← hws]; simp only [List.getElem?_map, List.getElem?_zipIdx, List.getElem?_eq_getElem hlen, Option.map_some, Nat.zero_add]
    have hb : ∀ w ∈ ws, w < 2 ^ 32 := fun w hw => by rw [← hws] at hw; obtain ⟨⟨_, _⟩, -, rfl⟩ := List.mem_map.1 hw; exact Nat.mod_lt _ (by norm_num)
    refine ⟨_, Nat.mod_lt _ (by norm_num), congrArg some (bits_pack ws hb _ _ hw), fun xs ys c hx hy hc y hd => ?_⟩
    have hc' : (if (en != 0) = true then (told.unit 0 2).part 32 (24 * R + M) else some 0) = some c := by
      by_cases h0 : en = 0
      · simpa [h0] using hc
      · simpa [h0] using hc
    have ho := product_out (l := l) (ca := ca) (cd := cd) (d := 4611756662049472512 + (1024 + o + x) / 16) hR hM (u := told.unit 0) rfl hx hy hc' hf
    have hc32 : c < 2 ^ 32 := by
      split_ifs at hc with h0
      · cases hc; norm_num
      · cases hu : told.unit 0 2 <;> rw [hu] at hc <;> simp only [Val.part, Option.some.injEq, reduceCtorEq] at hc
        rw [← hc]; exact Nat.mod_lt _ (by norm_num)
    have hy32 := dot_lt (K := core) (.inl rfl) hc32 hd
    have hn : (([(rowsOf k t.1 l ca 8, AsyncOperand.tmem), ((List.range 768).map fun v => sm k t.1 (put .fn o (x + 128 * (v / 32) + v % 32)), .src)] ++ if (en != 0) = true then [(rowsOf k t.1 l cd 24, AsyncOperand.acc)] else [])).length = 2 + (en != 0).toNat := by cases en != 0 <;> rfl
    rw [hn] at hos
    rw [hos, List.getElem?_eq_getElem hlen, hd] at ho
    rw [Option.some.inj ho, Option.getD_some, Nat.mod_eq_of_lt hy32]
end

end Lachesis.MegaMhc
