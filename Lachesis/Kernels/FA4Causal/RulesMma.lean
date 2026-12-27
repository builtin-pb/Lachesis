import Kernels.FA4Causal.RulesMeet

/-! # The products -/

namespace Lachesis.FA4Causal
open Front Flow

variable {k : KLaunch} {d : KDecoded} {q : Call} {t : Thread k} {n pc m tt j s : Nat} {b : Regs} {F : List Entry}

/-- The upper half of every descriptor. -/
def hiDesc : Nat := 1073758272
/-- What the `i`-th of eight products adds to a descriptor's lower half. -/
def nudge (i : Nat) : Nat := 2 * (i % 4) + 1024 * (i / 4)

/-! ## Where a descriptor's matrix lies -/

theorem xor_split {h l x : Nat} (hl : l < 128) (hx : x < 128) : (128 * h + l) ^^^ x = 128 * h + (l ^^^ x) := by
  have e1 : ((128 * h + l) ^^^ x) / 128 = h := by
    change _ / 2 ^ 7 = h
    rw [Nat.xor_div_two_pow, Nat.div_eq_of_lt hx, Nat.xor_zero]; omega
  have e2 : ((128 * h + l) ^^^ x) % 128 = l ^^^ x := by
    change _ % 2 ^ 7 = _
    rw [Nat.xor_mod_two_pow, Nat.mod_eq_of_lt hx, show (128 * h + l) % 2 ^ 7 = l by omega]
  omega

theorem low_swizzle : ∀ c < 64, ∀ y < 2, ∀ j < 8, (2 * c ^^^ 16 * j) + y = (2 * c + y) ^^^ 16 * j := by decide +kernel

/-- A number's byte in rows of 128 bytes, swizzled as the descriptors have it, is where `spot` puts it. -/
theorem swizzle {S R c y : Nat} (hS : S % 1024 = 0) (hc : c < 64) (hy : y < 2) :
    ((S + 128 * R + 2 * c) ^^^ (16 * (((S + 128 * R + 2 * c) / 128 + 8 - 0) % (128 / 16)))) + y = S + ((128 * R + 2 * c + y) ^^^ R % 8 * 16) := by
  have hj : ((S + 128 * R + 2 * c) / 128 + 8 - 0) % (128 / 16) = R % 8 := by omega
  have := low_swizzle c hc y hy (R % 8) (Nat.mod_lt _ (by decide))
  rw [hj, show S + 128 * R + 2 * c = 128 * (S / 128 + R) + 2 * c by omega, xor_split (by omega) (by omega), Nat.mul_comm (R % 8) 16,
    show 128 * R + 2 * c + y = 128 * R + (2 * c + y) by omega, xor_split (by omega) (by omega), ← this]
  omega

section
variable {o i r z y ld_ : Nat}
/-- Rows: 16 columns from `16 * i` on. -/
theorem at_rows (ho : o % 1024 = 0) (hz : z < 16) (hy : y < 2) :
    (⟨1024 + o + 32 * (i % 4) + 16384 * (i / 4), ld_, 1024, 0, 128⟩ : Desc).address false 2 r z + y = 1024 + spot2 o r (16 * i + z) y := by
  have e : (⟨1024 + o + 32 * (i % 4) + 16384 * (i / 4), ld_, 1024, 0, 128⟩ : Desc).address false 2 r z =
    (1024 + o + 32 * (i % 4) + 16384 * (i / 4) + 1024 * (r / 8) + 128 * (r % 8) + 2 * z) ^^^ (16 * (((1024 + o + 32 * (i % 4) + 16384 * (i / 4) + 1024 * (r / 8) + 128 * (r % 8) + 2 * z) / 128 + 8 - 0) % (128 / 16))) := rfl
  have e2 : 1024 + o + 32 * (i % 4) + 16384 * (i / 4) + 1024 * (r / 8) + 128 * (r % 8) + 2 * z = 1024 + o + 16384 * (i / 4) + 128 * r + 2 * ((16 * i + z) % 64) := by omega
  rw [e, e2, swizzle (by omega) (Nat.mod_lt _ (by decide)) hy, spot2, spot, show (16 * i + z) / 64 = i / 4 by omega]
  dsimp only; omega
/-- Columns: 16 rows from `16 * i` on. -/
theorem at_cols (ho : o % 1024 = 0) (hy : y < 2) :
    (⟨1024 + o + 2048 * i, 16384, 1024, 0, 128⟩ : Desc).address true 2 r z + y = 1024 + spot2 o (16 * i + z) r y := by
  have e : (⟨1024 + o + 2048 * i, 16384, 1024, 0, 128⟩ : Desc).address true 2 r z =
    (1024 + o + 2048 * i + 2 * (r % 64) + 16384 * (r / 64) + 128 * (z % 8) + 1024 * (z / 8)) ^^^ (16 * (((1024 + o + 2048 * i + 2 * (r % 64) + 16384 * (r / 64) + 128 * (z % 8) + 1024 * (z / 8)) / 128 + 8 - 0) % (128 / 16))) := by simp [Desc.address]
  have e2 : 1024 + o + 2048 * i + 2 * (r % 64) + 16384 * (r / 64) + 128 * (z % 8) + 1024 * (z / 8) = 1024 + o + 16384 * (r / 64) + 128 * (16 * i + z) + 2 * (r % 64) := by omega
  rw [e, e2, swizzle (by omega) (Nat.mod_lt _ (by decide)) hy, spot2, spot]
  dsimp only; omega
theorem spot_lt {R c y : Nat} (hR : R < 128) (hc : c < 64) (hy : y < 2) : spot R c y < 16384 := by
  unfold spot
  dsimp only
  rw [show 128 * R + 2 * c + y = 128 * R + (2 * c + y) by omega, xor_split (by omega) (by omega)]
  have : (2 * c + y) ^^^ R % 8 * 16 < 2 ^ 7 := Nat.xor_lt_two_pow (by omega) (by omega)
  omega
end

deriving instance DecidableEq for Desc, IDesc
theorem desc_q : ∀ u < 2, ∀ i < 8, Desc.of (descK (qAt u) + nudge i + 2 ^ 32 * hiDesc) = some ⟨1024 + qAt u + 32 * (i % 4) + 16384 * (i / 4), 16, 1024, 0, 128⟩ := by
  unfold descK; simp only [adr_eq]; decide +kernel
theorem desc_k : ∀ st < 3, ∀ i < 8, Desc.of (descK (kAt st) + nudge i + 2 ^ 32 * hiDesc) = some ⟨1024 + kAt st + 32 * (i % 4) + 16384 * (i / 4), 16, 1024, 0, 128⟩ := by
  unfold descK; simp only [adr_eq]; decide +kernel
theorem desc_v : ∀ st < 3, ∀ i < 8, Desc.of (descV (kAt st) + 128 * i + 2 ^ 32 * hiDesc) = some ⟨1024 + kAt st + 2048 * i, 16384, 1024, 0, 128⟩ := by
  unfold descV; simp only [adr_eq]; decide +kernel

/-! ## What a product reads and writes -/

/-- The bytes that an operand's descriptor names, in the order in which `Env.mmaReads` has them. -/
def matFp (e : Env Reg Loc) (dv : Nat) (tr : Bool) : Option Fp := (Desc.of dv).bind fun dc => ((List.range 128).flatMap fun r => ((List.range 16).filter fun z => z * 2 % 16 * 16 < 16 * 16).flatMap fun z => (List.range 2).map fun j =>
  e.window + dc.address tr 2 r z + j).mapM fun a => e.locate (.sp .shared) 1 a

theorem mapM_flat {α β γ δ : Type} {xs : List α} {ys : List β} {zs : List γ} {g : α → β → γ → Nat} {f : Nat → Option δ} {G : α → β → γ → δ} (h : ∀ x ∈ xs, ∀ y ∈ ys, ∀ z ∈ zs, f (g x y z) = some (G x y z)) :
    (xs.flatMap fun x => ys.flatMap fun y => zs.map fun z => g x y z).mapM f = some (xs.flatMap fun x => ys.flatMap fun y => zs.map fun z => G x y z) := by
  have e {ε : Type} (H : α → β → γ → ε) : (xs.flatMap fun x => ys.flatMap fun y => zs.map fun z => H x y z) = (xs.flatMap fun x => ys.flatMap fun y => zs.map fun z => (x, y, z)).map fun p => H p.1 p.2.1 p.2.2 := by
    simp only [List.map_flatMap, List.map_map]; rfl
  rw [e g, e G, List.mapM_map]
  refine mapM_all fun p hp => ?_
  obtain ⟨x, hx, hp⟩ := List.mem_flatMap.1 hp
  obtain ⟨y, hy, hp⟩ := List.mem_flatMap.1 hp
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hp
  exact h x hx y hy z hz

theorem mat_eq (h : Setup k d q) {dv ld_ st_ : Nat} {tr : Bool} {G : Nat → Nat → Nat → Nat} (hd : Desc.of dv = some ⟨st_, ld_, 1024, 0, 128⟩)
    (hG : ∀ r < 128, ∀ z < 16, ∀ y < 2, (⟨st_, ld_, 1024, 0, 128⟩ : Desc).address tr 2 r z + y = 1024 + G r z y ∧ G r z y < smBytes) :
    matFp (env k d t) dv tr = some ((List.range 128).flatMap fun r => (List.range 16).flatMap fun z => (List.range 2).map fun y => sm t.1 (G r z y)) := by
  unfold matFp
  rw [hd, Option.bind_some, show ((List.range 16).filter fun z => z * 2 % 16 * 16 < 16 * 16) = List.range 16 by decide]
  refine mapM_flat fun r hr z hz y hy => ?_
  rw [List.mem_range] at hr hz hy
  obtain ⟨e1, e2⟩ := hG r hr z hz y hy
  rw [h.window t, Nat.zero_add, e1, ← adr_eq]
  exact h.own t (.inl rfl) e2 (Nat.mod_one _) (Nat.mod_one _)

theorem rows_lt {o i r z y : Nat} (ho : o + 32768 ≤ smBytes) (hi : i < 8) (hr : r < 128) (hz : z < 16) (hy : y < 2) : spot2 o r (16 * i + z) y < smBytes := by
  have := spot_lt (c := (16 * i + z) % 64) hr (Nat.mod_lt _ (by decide)) hy
  unfold spot2; omega
theorem cols_lt {o i r z y : Nat} (ho : o + 32768 ≤ smBytes) (hi : i < 8) (hr : r < 128) (hz : z < 16) (hy : y < 2) : spot2 o (16 * i + z) r y < smBytes := by
  have := spot_lt (R := 16 * i + z) (c := r % 64) (by omega) (Nat.mod_lt _ (by decide)) hy
  unfold spot2; omega

theorem qAt_ok {u : Nat} (hu : u < 2) : qAt u % 1024 = 0 ∧ qAt u + 32768 ≤ smBytes := by have : smBytes = 232448 := rfl; unfold qAt; omega
theorem kAt_ok {st : Nat} (hs : st < 3) : kAt st % 1024 = 0 ∧ kAt st + 32768 ≤ smBytes := by have : smBytes = 232448 := rfl; unfold kAt; omega

theorem mat_q (h : Setup k d q) {u i : Nat} (hu : u < 2) (hi : i < 8) : matFp (env k d t) (descK (qAt u) + nudge i + 2 ^ 32 * hiDesc) false = some (rowsOf t.1 (qAt u) i) := by
  rw [rowsOf]
  exact mat_eq h (desc_q u hu i hi) fun r hr z hz y hy => ⟨at_rows (qAt_ok hu).1 hz hy, rows_lt (qAt_ok hu).2 hi hr hz hy⟩
theorem mat_k (h : Setup k d q) {st i : Nat} (hs : st < 3) (hi : i < 8) : matFp (env k d t) (descK (kAt st) + nudge i + 2 ^ 32 * hiDesc) false = some (rowsOf t.1 (kAt st) i) := by
  rw [rowsOf]
  exact mat_eq h (desc_k st hs i hi) fun r hr z hz y hy => ⟨at_rows (kAt_ok hs).1 hz hy, rows_lt (kAt_ok hs).2 hi hr hz hy⟩
theorem mat_v (h : Setup k d q) {st i : Nat} (hs : st < 3) (hi : i < 8) : matFp (env k d t) (descV (kAt st) + 128 * i + 2 ^ 32 * hiDesc) true = some (colsOf t.1 (kAt st) i) := by
  rw [colsOf]
  exact mat_eq h (desc_v st hs i hi) fun r hr z hz y hy => ⟨at_cols (kAt_ok hs).1 hy, cols_lt (kAt_ok hs).2 hi hr hz hy⟩

/-- A lane's columns of Tensor Memory from an address on. -/
theorem tmem_from {a r c : Nat} (hr : r < 128) (hc : a + c < 512) : (env k d t).locate (.sp .tmem) 1 (tmemAt a r c) = some (.cell t.1 r (a + c)) := by
  rw [show tmemAt a r c = r * 2 ^ 16 + (a + c) by unfold tmemAt; omega]; exact tmem_at hr hc

/-- The product as the registers give it. -/
def mmaAt (tmem acc : Bool) (dv av bv : Nat) : Mma := { prodOf tmem acc with d := dv, a := av, b := bv }

theorem mmaAt_eq (tmem acc : Bool) (dv av bv : Nat) : mmaAt tmem acc dv av bv = { dtype := 1, atype := 1, btype := 1, transA := false, transB := tmem, n := 128, m := 128, sat := false, kind := .f16, aTmem := tmem, d := dv, a := av, b := bv, accumulate := acc, masks := [], scales := none } := rfl

theorem outs_at (tmem acc : Bool) (dv av bv : Nat) (f) (vs : List Val) : (mmaAt tmem acc dv av bv).outs f vs 1 0 = (prodOf tmem acc).outs f vs 1 0 := by
  have : (mmaAt tmem acc dv av bv).cells 1 0 = (prodOf tmem acc).cells 1 0 := by
    unfold Mma.cells
    have h1 : ∀ l, (mmaAt tmem acc dv av bv).on 0 l = true := fun l => by simp [Mma.on, mmaAt, prodOf]
    have h2 : ∀ l, (prodOf tmem acc).on 0 l = true := fun l => by simp [Mma.on, prodOf]
    simp only [h1, h2]; rfl
  unfold Mma.outs; rw [this]; rfl
theorem outs_length (tmem acc : Bool) (f) (vs : List Val) : ((prodOf tmem acc).outs f vs 1 0).length = 128 * 128 := by
  unfold Mma.outs
  rw [List.length_map, List.length_zipIdx]
  cases tmem <;> cases acc <;> decide +kernel

theorem cells_at {tmem acc : Bool} {a av bv : Nat} (ha : a + 128 ≤ 512) : (env k d t).mmaCells (mmaAt tmem acc a av bv) some 1 0 = some (plate t.1 a) := by
  have e : (mmaAt tmem acc a av bv).cells 1 0 = (List.range 128).flatMap fun r => (List.range 128).map fun n => (r, n) := by
    unfold Mma.cells
    have h1 : ∀ l, (mmaAt tmem acc a av bv).on 0 l = true := fun l => by simp [Mma.on, mmaAt, prodOf]
    simp only [h1, List.filter_true, show (mmaAt tmem acc a av bv).n = 128 from rfl, Nat.div_one, show (mmaAt tmem acc a av bv).m = 128 from rfl]
  unfold Env.mmaCells plate
  rw [e, show ((List.range 128).flatMap fun r => (List.range 128).map fun n => Loc.cell t.1 r (a + n)) = ((List.range 128).flatMap fun r => (List.range 128).map fun n => (r, n)).map fun p => Loc.cell t.1 p.1 (a + p.2) by simp only [List.map_flatMap, List.map_map]; rfl]
  refine mapM_all fun p hp => ?_
  obtain ⟨r, hr, hp⟩ := List.mem_flatMap.1 hp
  obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hp
  rw [List.mem_range] at hr hn
  have : (env k d t).locate (.sp .tmem) 1 (tmemAt a r n) = some (.cell t.1 r (a + n)) := tmem_from hr (by omega)
  change ((env k d t).locate (.sp .tmem) 1 (tmemAt a r n)).bind some = _
  rw [this]; rfl

theorem plate_ne (c a : Nat) : (plate c a).isEmpty = false := by
  rw [List.isEmpty_eq_false_iff]; unfold plate
  exact List.ne_nil_of_mem (List.mem_flatMap.2 ⟨0, List.mem_range.2 (by decide), List.mem_map.2 ⟨0, List.mem_range.2 (by decide), rfl⟩⟩)

/-- 16 probabilities to a row, two to a cell. -/
theorem span_prob {u i : Nat} (hu : u < 2) (hi : i < 8) : (env k d t).span (tmemAt (64 + 128 * u) 0 (8 * i)) 128 8 = some (probOf t.1 u i) := by
  have e0 : tmemAt (64 + 128 * u) 0 (8 * i) = 64 + 128 * u + 8 * i := by unfold tmemAt; omega
  unfold Env.span probOf
  rw [e0, show ((List.range 128).flatMap fun r => (List.range 8).map fun j => Loc.cell t.1 r (64 + 128 * u + 8 * i + j)) = ((List.range 128).flatMap fun r => (List.range 8).map fun j => (r, j)).map fun p => Loc.cell t.1 p.1 (64 + 128 * u + 8 * i + p.2) by simp only [List.map_flatMap, List.map_map]; rfl,
    show ((List.range 128).flatMap fun r => (List.range 8).map (tmemAt (64 + 128 * u + 8 * i) r)) = ((List.range 128).flatMap fun r => (List.range 8).map fun j => (r, j)).map fun p => tmemAt (64 + 128 * u + 8 * i) p.1 p.2 by simp only [List.map_flatMap, List.map_map]; rfl, List.mapM_map]
  refine mapM_all fun p hp => ?_
  obtain ⟨r, hr, hp⟩ := List.mem_flatMap.1 hp
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hp
  rw [List.mem_range] at hr hj
  exact tmem_from hr (by omega)

theorem mapM_some' {α : Type} : ∀ l : List α, l.mapM some = some l
  | [] => rfl
  | a :: l => by rw [List.mapM_cons, mapM_some' l]; rfl

/-- A shared operand's bytes, as `Env.mmaReads` has them. -/
def opFp (e : Env Reg Loc) (kd : MmaKind) (dv : Nat) (tr : Bool) (m code : Nat) : Option Fp := (Desc.of dv).bind fun dc => ((List.range m).flatMap fun r =>
  ((List.range (kd.k * kd.bits / 8 / kd.bytes)).filter fun z => z * kd.bytes % 16 * kd.bits < 16 * kd.width code).flatMap fun z => (List.range kd.bytes).map fun j => e.window + dc.address tr kd.bytes r z + j).mapM fun a => e.locate (.sp .shared) 1 a
theorem reads_src {e : Env Reg Loc} {x : Mma} {A B D : Fp} (ht : x.aTmem = false) (hsc : x.scales = none) (hA : opFp e x.kind x.a x.transA x.m x.atype = some A) (hB : opFp e x.kind x.b x.transB x.n x.btype = some B)
    (hD : e.mmaCells x some 1 0 = some D) (hne : D.isEmpty = false) : e.mmaReads x [.own] 0 = some ([(A, .src), (B, .src)] ++ if x.accumulate then [(D, .acc)] else []) := by
  unfold opFp at hA hB
  unfold Env.mmaReads
  simp only [List.getElem?_cons_zero, ht, hsc, Option.bind_eq_bind, Option.bind_some, List.length_singleton, Nat.div_one, Bool.false_eq_true, ↓reduceIte, hA, Option.map_some, List.mapM_cons, List.mapM_nil, hB, Option.pure_def, hD, hne]
  cases x.accumulate <;> rfl
theorem reads_tmem {e : Env Reg Loc} {x : Mma} {A B D : Fp} (ht : x.aTmem = true) (hsc : x.scales = none) (hA : e.span x.a tmemLanes (x.kind.k * x.kind.bits / 32) = some A) (hB : opFp e x.kind x.b x.transB x.n x.btype = some B)
    (hD : e.mmaCells x some 1 0 = some D) (hne : D.isEmpty = false) : e.mmaReads x [.own] 0 = some ([(A, .tmem), (B, .src)] ++ if x.accumulate then [(D, .acc)] else []) := by
  unfold opFp at hB
  unfold Env.mmaReads
  simp only [List.getElem?_cons_zero, ht, hsc, Option.bind_eq_bind, Option.bind_some, List.length_singleton, Nat.div_one, ↓reduceIte, hA, mapM_some', Option.map_some, List.mapM_cons, List.mapM_nil, hB, Option.pure_def, hD, hne, Bool.false_eq_true]
  cases x.accumulate <;> rfl

theorem opFp_f16 (e : Env Reg Loc) (dv : Nat) (tr : Bool) : opFp e .f16 dv tr 128 1 = matFp e dv tr := by
  unfold opFp matFp
  rw [show MmaKind.f16.k * MmaKind.f16.bits / 8 / MmaKind.f16.bytes = 16 from rfl, show MmaKind.f16.bytes = 2 from rfl, show MmaKind.f16.bits = 16 from rfl, show MmaKind.f16.width 1 = 16 from rfl]

/-- What a product reads, in order. -/
theorem reads_at {tmem acc : Bool} {a av bv : Nat} {A B : Fp} (ha : a + 128 ≤ 512) (hA : if tmem then (env k d t).span av 128 8 = some A else matFp (env k d t) av false = some A) (hB : matFp (env k d t) bv tmem = some B) :
    (env k d t).mmaReads (mmaAt tmem acc a av bv) [.own] 0 = some ([(A, if tmem then .tmem else .src), (B, .src)] ++ if acc then [(plate t.1 a, .acc)] else []) := by
  have hc := cells_at (k := k) (d := d) (t := t) (tmem := tmem) (acc := acc) (av := av) (bv := bv) ha
  cases tmem with
  | false =>
    rw [mmaAt_eq] at hc ⊢
    exact reads_src rfl rfl (show opFp _ .f16 av false 128 1 = some A by rw [opFp_f16]; simpa using hA) (show opFp _ .f16 bv false 128 1 = some B by rw [opFp_f16]; exact hB) hc (plate_ne _ _)
  | true =>
    rw [mmaAt_eq] at hc ⊢
    exact reads_tmem rfl rfl (show Env.span _ av 128 (MmaKind.f16.k * MmaKind.f16.bits / 32) = some A by rw [show MmaKind.f16.k * MmaKind.f16.bits / 32 = 8 from rfl]; simpa using hA) (show opFp _ .f16 bv true 128 1 = some B by rw [opFp_f16]; exact hB) hc (plate_ne _ _)

/-! ## The step -/

theorem words_fit {x : Mma} {arch : Nat} {f} (hf : x.arith arch = some f) {vs : List Val} (g : Nat → Nat) :
    ∀ p ∈ (x.outs f vs 1 0).zip ((x.outs f vs 1 0).zipIdx.map fun (e, j) => e.getD (g j) % 2 ^ 32), p.2 < 2 ^ 32 ∧ p.1.all (· == p.2) := by
  rintro ⟨e, w⟩ hp
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hp
  simp only [List.getElem?_zip_eq_some, List.getElem?_map, List.getElem?_zipIdx, Option.map_map, Option.map_eq_some_iff] at hj
  obtain ⟨he, e', he', rfl⟩ := hj
  cases he.symm.trans he'
  refine ⟨Nat.mod_lt _ (by decide), ?_⟩
  cases e with
  | none => rfl
  | some v => exact beq_iff_eq.2 (Nat.mod_eq_of_lt (Mma.word_of_out hf (List.mem_of_getElem? he))).symm

theorem arith_at (tmem acc : Bool) (dv av bv : Nat) : (mmaAt tmem acc dv av bv).arith Env.b300 = (prodOf tmem acc).arith Env.b300 := rfl
theorem arith_some (tmem acc : Bool) : ((prodOf tmem acc).arith Env.b300).isSome = true := by
  have : ((prodOf false false).arith Env.b300).isSome = true := by decide +kernel
  exact this

theorem Go.mma (h : Setup k d q) {sn : Nat} {ac : Act} {tmem acc : Bool} {g w a av bv : Nat} {o' : Option Nat} {A B : Fp} {ra rA rB ri en : Src Reg} (hp : Nat.blt pc 5840 = true) (hc : line pc = (some (g, true), .mma .f16 ra 0 rA o' rB ri [] none en)) (hg : b.lookup g = some w) (hw : w ≠ 0)
    (hx : ∀ s, At s pc m b → (env k d t).mmaOf s .f16 ra 0 rA o' rB ri [] none en = some (mmaAt tmem acc a av bv)) (hok : (mmaAt tmem acc a av bv).ok 1 = true) (ha : a + 128 ≤ 512)
    (hA : if tmem then (env k d t).span av 128 8 = some A else matFp (env k d t) av false = some A) (hB : matFp (env k d t) bv tmem = some B)
    (hsite : ac.site = none) (hh : ∀ r, Heeds ac r) (did : ∀ U, Product t.1 a A B tmem acc U → Did k q t.1 (wp t) (ln t) m ac ⟨[[.issue (.mma a (128, 128))]], [U]⟩)
    (cont : Go k d q t n (pc + 1) m b F) : Go k d q t (n + 1) pc m b (⟨tt, j, sn, ac⟩ :: F) := by
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 (arith_some tmem acc)
  have harch : (env k d t).arch = Env.b300 := h.host.arch
  have hf' : (mmaAt tmem acc a av bv).arith (env k d t).arch = some f := by rw [harch, arith_at]; exact hf
  have hR := reads_at (k := k) (d := d) (t := t) (acc := acc) ha hA hB
  have hD := cells_at (k := k) (d := d) (t := t) (tmem := tmem) (acc := acc) (av := av) (bv := bv) ha
  let RL : List (Fp × AsyncOperand) := [(A, if tmem then .tmem else .src), (B, .src)] ++ if acc then [(plate t.1 a, .acc)] else []
  let U (told : Told) (pick : Pick) : List (Access Loc Nat .unit) := RL.zipIdx.map (fun ((fp, op), j) => (⟨fp, .read .weak (.feed op) (told.unit 0 j)⟩ : Access Loc Nat .unit)) ++
    [⟨plate t.1 a, .write .weak ((((mmaAt tmem acc a av bv).outs f ((List.range RL.length).map (told.unit 0)) 1 0).zipIdx.map fun (e, i) => e.getD (pick.num (Nat.pair 0 i)) % 2 ^ 32).foldr (fun w acc => w + 2 ^ 32 * acc) 0)⟩]
  have key : ∀ s, At s pc m b → ∀ told pick, Instr.step (env k d t) s told pick (.mma .f16 ra 0 rA o' rB ri [] none en) = some (⟨[[.issue (.mma a (128, 128))]], [U told pick]⟩, s.adv) := fun s hs told pick => by
    simp only [Instr.step, hx s hs, sides_eq h, hf', hR, hD, Option.bind_eq_bind, Option.bind_some, List.length_singleton, show (guard ((mmaAt tmem acc a av bv).ok 1 = true) : Option Unit) = some () from ite_eq_left hok, show List.range 1 = [0] from rfl, List.mapM_cons, List.mapM_nil,
      show ([Side.own] : List (Side Loc))[0]? = some Side.own from rfl, plate_ne, Bool.false_eq_true, ↓reduceIte]
    rfl
  have prod : ∀ told pick, Product t.1 a A B tmem acc (U told pick) := fun told pick => by
    have fit := words_fit (x := mmaAt tmem acc a av bv) (by rw [arith_at]; exact hf) (vs := (List.range RL.length).map (told.unit 0)) fun i => pick.num (Nat.pair 0 i)
    have hlen : ((mmaAt tmem acc a av bv).outs f ((List.range RL.length).map (told.unit 0)) 1 0).length = 128 * 128 := (congrArg List.length (outs_at tmem acc a av bv f _)).trans (outs_length tmem acc f _)
    refine ⟨told.unit 0 0, told.unit 0 1, told.unit 0 2, ((mmaAt tmem acc a av bv).outs f ((List.range RL.length).map (told.unit 0)) 1 0).zipIdx.map fun (e, i) => e.getD (pick.num (Nat.pair 0 i)) % 2 ^ 32, f, hf, ?_, by rw [List.length_map, List.length_zipIdx, hlen], ?_⟩
    · cases acc <;> rfl
    · have e : ([told.unit 0 0, told.unit 0 1] ++ if acc then [told.unit 0 2] else []) = (List.range RL.length).map (told.unit 0) := by cases acc <;> rfl
      dsimp only
      rw [e]
      have eo := outs_at tmem acc a av bv f ((List.range RL.length).map (told.unit 0))
      exact ⟨outs_length tmem acc f _, fun p hp => fit p ((congrArg (fun z => p ∈ List.zip z _) eo.symm).mp hp)⟩
  have hz : ac.meets = 0 := by rw [Act.meets, hsite]; rfl
  have hgd : ∀ s, At s pc m b → Guard.eval (env k d t) s (some (g, true)) = some true := fun s hs => by rw [hs.guard hg]; simp [hw]
  intro s hs
  have hl := hs.fetch (h.text t) hp hc
  refine .inr (.inr ⟨(show Can _ _ _ from ⟨.all, .all, _, _, key s hs _ _⟩).valid hl (hgd s hs), fun r z hv _ => .inl ?_⟩)
  obtain ⟨told, pick, hr⟩ := took hl (hgd s hs) hv
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ((key s hs told pick).symm.trans hr))
  have D := did _ (prod told pick)
  refine ⟨some ⟨⟨tt, j, sn, ac⟩, m⟩, F, ⟨rfl, hs.mt.symm, D, ⟨fun st hst o ins hm => ?_, hh _⟩, by rw [hz]; rfl⟩, cont _ hs.next⟩
  obtain rfl := List.mem_singleton.1 hst
  cases List.mem_singleton.1 hm

theorem idesc_eq : IDesc.of 136316048 = some ⟨1, 1, 1, false, false, 128, 128, false⟩ ∧ IDesc.of 136381584 = some ⟨1, 1, 1, false, true, 128, 128, false⟩ := by decide +kernel
theorem ok_scores {u : Nat} (hu : u < 2) (acc : Bool) (av bv : Nat) : (mmaAt false acc (128 * u) av bv).ok 1 = true := by
  rw [mmaAt_eq]; simp only [Mma.ok, Mma.splitD, MmaKind.block, Bool.not_false, Bool.true_or, Bool.true_and]; interval_cases u <;> simp <;> decide
theorem ok_sums {u i : Nat} (hu : u < 2) (hi : i < 8) (acc : Bool) (bv : Nat) : (mmaAt true acc (256 + 128 * u) (tmemAt (64 + 128 * u) 0 (8 * i)) bv).ok 1 = true := by
  rw [mmaAt_eq]; simp only [Mma.ok, Mma.splitD, MmaKind.block]; interval_cases u <;> interval_cases i <;> simp <;> decide
theorem addr0 {y : Nat} (h : y < 2 ^ 32) : tmemAt y 0 0 = y := by unfold tmemAt; omega

/-- The `i`-th product of a half's queries with a stage's keys, by the elected lane. -/
theorem Go.scores (h : Setup k d q) {u st i g w : Nat} {A B a dsc en : Src Reg} {va vb : Nat} (hp : Nat.blt pc 5840 = true) (hc : line pc = (some (g, true), .mma .f16 a 0 A none B dsc [] none en)) (hg : b.lookup g = some w) (hw : w ≠ 0)
    (hu : u < 2) (hst : st < 3) (hi : i < 8) (ha : opd 0 b a = some (128 * u)) (hA : opd 0 b A = some va) (hB : opd 0 b B = some vb) (hd : opd 0 b dsc = some 136316048) (hen : opd 0 b en = some (if i = 0 then 0 else 1))
    (ea : va = descK (qAt u) + nudge i + 2 ^ 32 * hiDesc) (eb : vb = descK (kAt st) + nudge i + 2 ^ 32 * hiDesc)
    (cont : Go k d q t n (pc + 1) m b F) : Go k d q t (n + 1) pc m b (⟨tt, j, s, .scores u st i⟩ :: F) := by
  subst ea eb
  refine Go.mma h (sn := s) (tmem := false) (acc := decide (i ≠ 0)) (a := 128 * u) (av := descK (qAt u) + nudge i + 2 ^ 32 * hiDesc) (bv := descK (kAt st) + nudge i + 2 ^ 32 * hiDesc) hp hc hg hw (fun s hs => ?_) (ok_scores hu _ _ _) (by omega) (by simpa using mat_q h hu hi) (mat_k h hst hi) rfl (fun _ => trivial) (fun U hU => .scores hU) cont
  simp only [Env.mmaOf, hs.kn.opd (h.text t) ha, hs.kn.opd (h.text t) hA, hs.kn.opd (h.text t) hB, hs.kn.opd (h.text t) hd, hs.kn.opd (h.text t) hen, idesc_eq.1, Option.bind_eq_bind, Option.bind_some, Option.pure_def, List.mapM_nil, addr0 (show 128 * u < 2 ^ 32 by omega)]
  by_cases e : i = 0
  · subst e; rfl
  · simp only [e, ↓reduceIte]; simp [mmaAt, prodOf, e]
/-- The `i`-th product of a half's probabilities with a stage's values. -/
theorem Go.sums (h : Setup k d q) {u st i i' g w : Nat} {acc : Bool} {A B a dsc en : Src Reg} {vb ve : Nat} (hp : Nat.blt pc 5840 = true) (hc : line pc = (some (g, true), .mma .f16 a 0 A (some (8 * i)) B dsc [] none en)) (hg : b.lookup g = some w) (hw : w ≠ 0)
    (hu : u < 2) (hst : st < 3) (hi : i < 8) (ha : opd 0 b a = some (256 + 128 * u)) (hA : opd 0 b A = some (64 + 128 * u)) (hB : opd 0 b B = some vb) (hd : opd 0 b dsc = some 136381584) (hen : opd 0 b en = some ve) (hacc : (ve ≠ 0) ↔ acc = true)
    (e : i' = i) (eb : vb = descV (kAt st) + 128 * i + 2 ^ 32 * hiDesc)
    (cont : Go k d q t n (pc + 1) m b F) : Go k d q t (n + 1) pc m b (⟨tt, j, s, .sums u st i' acc⟩ :: F) := by
  subst e eb
  refine Go.mma h (tmem := true) (acc := acc) (a := 256 + 128 * u) (av := tmemAt (64 + 128 * u) 0 (8 * i')) (bv := descV (kAt st) + 128 * i' + 2 ^ 32 * hiDesc) hp hc hg hw (fun s hs => ?_) (ok_sums hu hi _ _) (by omega) (by simpa using span_prob hu hi) (mat_v h hst hi) rfl (fun _ => trivial) (fun U hU => .sums hU) cont
  simp only [Env.mmaOf, hs.kn.opd (h.text t) ha, hs.kn.opd (h.text t) hA, hs.kn.opd (h.text t) hB, hs.kn.opd (h.text t) hd, hs.kn.opd (h.text t) hen, idesc_eq.2, Option.bind_eq_bind, Option.bind_some, Option.pure_def, List.mapM_nil, addr0 (show 256 + 128 * u < 2 ^ 32 by omega)]
  have : (ve != 0) = acc := by cases acc <;> simp_all
  rw [this]; rfl
end Lachesis.FA4Causal
