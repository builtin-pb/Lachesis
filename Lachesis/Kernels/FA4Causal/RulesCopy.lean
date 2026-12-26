import Kernels.FA4Causal.RulesMma
import Kernels.FA4Causal.RulesSeg
import Proofs.Kit.Copy

/-! # The copies between the host's memory and shared memory -/

namespace Lachesis.FA4Causal
open Front Flow

variable {k : KLaunch} {d : KDecoded} {q : Call} {t : Thread k} {n pc m tt j s : Nat} {b : Regs} {F : List Entry}

/-- The number of an input's map. -/
def Input.no : Input → Nat | .q => 0 | .k => 1 | .v => 2

/-! ## A tile's bytes

The tile has 128 rows of 64 numbers of two bytes; `(r, e, y)` is byte `y` of number `e` of row `r`.
-/

theorem mem_idx {i : Nat × Nat × Nat} : i ∈ idx ↔ i.1 < 128 ∧ i.2.1 < 64 ∧ i.2.2 < 2 := by
  obtain ⟨r, e, y⟩ := i
  simp [idx]
theorem idx_length : idx.length = 16384 := by decide +kernel
theorem idx_nodup : idx.Nodup := by
  unfold idx
  rw [List.nodup_flatMap]
  refine ⟨fun r _ => ?_, List.nodup_range.imp fun {a b} hab => ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun e _ => List.nodup_range.map fun a b h => by simpa using h, List.nodup_range.imp fun {a b} hab => ?_⟩
    intro x h1 h2
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 h1
    obtain ⟨_, -, h⟩ := List.mem_map.1 h2
    simp only [Prod.mk.injEq] at h; exact hab h.2.1.symm
  · intro x h1 h2
    obtain ⟨_, -, h1⟩ := List.mem_flatMap.1 h1
    obtain ⟨_, -, h2⟩ := List.mem_flatMap.1 h2
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 h1
    obtain ⟨_, -, h⟩ := List.mem_map.1 h2
    simp only [Prod.mk.injEq] at h; exact hab h.1.symm

theorem spot_low {r e y : Nat} (he : e < 64) (hy : y < 2) : spot r e y = 128 * r + ((2 * e + y) ^^^ r % 8 * 16) ∧ ((2 * e + y) ^^^ r % 8 * 16) < 128 := by
  refine ⟨?_, Nat.xor_lt_two_pow (n := 7) (by omega) (by omega)⟩
  unfold spot; dsimp only
  rw [show 128 * r + 2 * e + y = 128 * r + (2 * e + y) by omega, xor_split (by omega) (by omega)]
theorem spot_inj {r e y r' e' y' : Nat} (he : e < 64) (hy : y < 2) (he' : e' < 64) (hy' : y' < 2) (h : spot r e y = spot r' e' y') : r = r' ∧ e = e' ∧ y = y' := by
  obtain ⟨h1, h2⟩ := spot_low (r := r) he hy
  obtain ⟨h1', h2'⟩ := spot_low (r := r') he' hy'
  obtain rfl : r = r' := by omega
  have := congrArg (· ^^^ r % 8 * 16) (show (2 * e + y) ^^^ r % 8 * 16 = (2 * e' + y') ^^^ r % 8 * 16 by omega)
  simp only [Nat.xor_xor_cancel_right] at this
  omega
theorem spot_onto {p : Nat} (hp : p < 16384) : ∃ i ∈ idx, spot i.1 i.2.1 i.2.2 = p := by
  have hl : (p % 128 ^^^ p / 128 % 8 * 16) < 128 := Nat.xor_lt_two_pow (n := 7) (by omega) (by omega)
  refine ⟨(p / 128, (p % 128 ^^^ p / 128 % 8 * 16) / 2, (p % 128 ^^^ p / 128 % 8 * 16) % 2), mem_idx.2 ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩, ?_⟩
  dsimp only
  rw [(spot_low (by omega) (by omega)).1, Nat.div_add_mod, Nat.xor_xor_cancel_right]; omega

section
variable (base cols rows row head batch : Nat) (x0 x1 : Int) (hh bb sh : Nat)

/-- Is a number of the tile in the tensor? And its byte's address. -/
def inb (i : Nat × Nat × Nat) : Bool := decide (0 ≤ x0 + i.2.1 ∧ x0 + i.2.1 < cols ∧ 0 ≤ x1 + i.1 ∧ x1 + i.1 < rows)
def gadr (i : Nat × Nat × Nat) : Nat := base + ((x0 + i.2.1).toNat * 2 + (x1 + i.1).toNat * row + hh * head + bb * batch) + i.2.2

/-- The boxes' order: 64 numbers of each of 128 rows, of one head and one sequence. -/
theorem box_eq : (([⟨cols, 2, 64, 1⟩, ⟨rows, row, 128, 1⟩, ⟨hh, head, 1, 1⟩, ⟨bb, batch, 1, 1⟩] : List Axis).foldr (fun a qs => qs.flatMap fun q => (List.range ((a.box + a.step - 1) / a.step)).map (· :: q)) [[]]).zipIdx =
    (List.range 128).flatMap fun r => (List.range 64).map fun e => ([e, r, 0, 0], 64 * r + e) := by
  simp only [List.foldr_cons, List.foldr_nil]
  decide +kernel

/-- **The bytes of a tile** through a map of the contract's: each number's in the tensor from its place, the others from nowhere, to the places of `spot`. -/
theorem view_bytes (q : Call) (hok : (q.view base cols rows row head batch).Ok) (hhb : hh < q.heads ∧ bb < q.batches) (hal : (base + (x0.toNat * 2 + hh * head + bb * batch)) % 16 = 0) (h0 : 0 ≤ x0) (hsh : sh % 1024 = 0) (hrow : row % 16 = 0) :
    (q.view base cols rows row head batch).bytes [x0, x1, (hh : Int), (bb : Int)] sh =
      some (idx.map fun i => (if inb cols rows x0 x1 i then some (gadr base row head batch x0 x1 hh bb i) else none, sh + spot i.1 i.2.1 i.2.2)) := by
  let mp := q.view base cols rows row head batch
  let a0 : Axis := ⟨cols, 2, 64, 1⟩
  let nn := fun (a : Axis) => (a.box + a.step - 1) / a.step
  let cs := [x0, x1, (hh : Int), (bb : Int)].modifyHead (· / (mp.pack : Int))
  let qs' := mp.axes.foldr (fun a qs => qs.flatMap fun q => (List.range (nn a)).map (· :: q)) [[]]
  let body := fun (z : List Nat × Nat) =>
    let xs := ((cs.zip mp.axes).zip z.1).map fun ((c, a), j) => (c + (j * a.step : Nat), a)
    let g := if xs.all fun (x, a) => 0 ≤ x ∧ x < a.size then some (mp.base + (xs.map fun (x, a) => x.toNat * a.stride).sum) else none
    (List.range a0.stride).map fun b =>
      let l := sh + z.2 / nn a0 * mp.pitch + z.2 % nn a0 * (a0.stride + mp.pad) + b
      (g.map (· + b), l ^^^ l / 128 % (mp.span / mp.atom) * mp.atom)
  have hcs : cs = [x0, x1, (hh : Int), (bb : Int)] := by simp [cs, mp, Call.view]
  have hguard : mp.Ok ∧ cs.length = mp.axes.length ∧ ((mp.base : Int) + ((cs.zip mp.axes).map fun (c, a) => c * a.stride).sum) % 16 = 0 := by
    refine ⟨hok, by rw [hcs]; rfl, ?_⟩
    rw [hcs]
    simp only [mp, Call.view, List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have hx : ((x0.toNat : Nat) : Int) = x0 := Int.toNat_of_nonneg h0
    have hr : (x1 * (row : Int)) % 16 = 0 := Int.emod_eq_zero_of_dvd (Dvd.dvd.mul_left (by omega) _)
    push_cast at hal ⊢
    have hal' : ((base : Int) + (x0 * 2 + hh * head + bb * batch)) % 16 = 0 := by rw [← hx]; exact_mod_cast hal
    omega
  have hb : mp.bytes [x0, x1, (hh : Int), (bb : Int)] sh = some (qs'.zipIdx.flatMap body) := by
    unfold Tmap.bytes
    rw [show mp.axes.head? = some a0 from rfl, Option.bind_eq_bind, Option.bind_some]
    rw [show (guard (([x0, x1, (hh : Int), (bb : Int)].headD 0) % (mp.pack : Int) = 0 ∧ (mp.pad = 0 ∨ ([x0, x1, (hh : Int), (bb : Int)].headD 0) % 128 = 0)) : Option Unit) = some () by
      exact ite_eq_left ⟨by simp [mp, Call.view], .inl rfl⟩, Option.bind_eq_bind, Option.bind_some]
    dsimp only
    rw [show (guard (mp.Ok ∧ ([x0, x1, (hh : Int), (bb : Int)].modifyHead (· / (mp.pack : Int))).length = mp.axes.length ∧ _) : Option Unit) = some () from ite_eq_left hguard, Option.bind_some]
    rfl
  have hbody (r e : Nat) (hr : r < 128) (he : e < 64) : body ([e, r, 0, 0], 64 * r + e) = (List.range 2).map fun y => (if inb cols rows x0 x1 (r, e, y) then some (gadr base row head batch x0 x1 hh bb (r, e, y)) else none, sh + spot r e y) := by
    have hpitch : mp.pitch = 128 := by simp [Tmap.pitch, mp, Call.view]
    have hn : nn a0 = 64 := by simp [nn, a0]
    have e1 : (64 * r + e) / nn a0 = r := by rw [hn]; omega
    have e2 : (64 * r + e) % nn a0 = e := by rw [hn]; omega
    have hxs : ((cs.zip mp.axes).zip [e, r, 0, 0]).map (fun ((c, a), j) => (c + (j * a.step : Nat), a)) = [(x0 + e, a0), (x1 + r, ⟨rows, row, 128, 1⟩), ((hh : Int), ⟨q.heads, head, 1, 1⟩), ((bb : Int), ⟨q.batches, batch, 1, 1⟩)] := by
      rw [hcs]; simp [mp, Call.view, a0]
    simp only [body, hxs, e1, e2, hpitch]
    refine List.map_congr_left fun y hy => ?_
    rw [List.mem_range] at hy
    change y < 2 at hy
    refine Prod.ext ?_ ?_
    · have hall : ([(x0 + e, a0), (x1 + r, (⟨rows, row, 128, 1⟩ : Axis)), ((hh : Int), ⟨q.heads, head, 1, 1⟩), ((bb : Int), ⟨q.batches, batch, 1, 1⟩)].all fun (x, a) => decide (0 ≤ x ∧ x < a.size)) = inb cols rows x0 x1 (r, e, y) := by
        rw [Bool.eq_iff_iff]
        simp [a0, inb]; omega
      dsimp only
      rw [hall]
      cases inb cols rows x0 x1 (r, e, y)
      · rfl
      · simp only [↓reduceIte, Option.map_some, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.toNat_natCast, Nat.add_zero, gadr]
        rw [show mp.base = base from rfl, show a0.stride = 2 from rfl]
        congr 2; omega
    · dsimp only
      rw [show mp.span / mp.atom = 8 from (show (128 : Nat) / 16 = 8 from rfl), show mp.atom = 16 from rfl, show a0.stride + mp.pad = 2 from rfl, show sh + r * 128 + e * 2 + y = 128 * (sh / 128 + r) + (2 * e + y) by omega,
        show (128 * (sh / 128 + r) + (2 * e + y)) / 128 % 8 = r % 8 by omega, xor_split (by omega) (by omega), (spot_low he hy).1]
      omega
  rw [hb, show qs'.zipIdx = _ from box_eq cols rows row head batch q.heads q.batches, idx]
  congr 1
  simp only [List.map_flatMap, List.flatMap_assoc, List.flatMap_map, List.map_map]
  refine List.flatMap_congr fun r hr => List.flatMap_congr fun e he => ?_
  rw [hbody r e (List.mem_range.1 hr) (List.mem_range.1 he)]
  rfl
end

/-! ## Where a map's bytes are -/

/-- The part of the tile that is in the tensor, and the rest. -/
def ins (cols rows : Nat) (x0 x1 : Int) : List (Nat × Nat × Nat) := idx.filter fun i => inb cols rows x0 x1 i
def outs_ (cols rows : Nat) (x0 x1 : Int) : List (Nat × Nat × Nat) := idx.filter fun i => !inb cols rows x0 x1 i

section
variable {α : Type} {I : List α} {P : α → Bool} {A u : α → Nat}
theorem split_some : (I.map fun i => (if P i then some (A i) else none, u i)).filter (·.1.isSome) = (I.filter P).map fun i => (some (A i), u i) := by
  induction I with
  | nil => rfl
  | cons a I ih => cases h : P a <;> simp [h, ih]
theorem split_none : (I.map fun i => (if P i then some (A i) else none, u i)).filter (·.1.isNone) = (I.filter fun i => !P i).map fun i => (none, u i) := by
  induction I with
  | nil => rfl
  | cons a I ih => cases h : P a <;> simp [h, ih]
theorem split_from : (I.map fun i => (if P i then some (A i) else none, u i)).filterMap (·.1) = (I.filter P).map A := by
  induction I with
  | nil => rfl
  | cons a I ih => cases h : P a <;> simp [h, ih]
theorem split_to : (I.map fun i => (if P i then some (A i) else none, u i)).filterMap (fun p => p.1.map fun _ => p.2) = (I.filter P).map u := by
  induction I with
  | nil => rfl
  | cons a I ih => cases h : P a <;> simp [h, ih]
end

/-- The place of an address in the host's memory. -/
def hostAt (k : KLaunch) (n : Nat) : Loc := (k.allocLoc 1 n).getD (sm 0 0)
theorem hostAt_of {n : Nat} (h : (k.allocLoc 1 n).isSome) : k.allocLoc 1 n = some (hostAt k n) := by
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 h; rw [hostAt, hl]; rfl
theorem buffer_at (h : Setup k d q) {p n j : Nat} (hb : k.Buffer p n) (hj : j < n) : (k.allocLoc 1 (p + j)).isSome := by
  obtain ⟨A, hA, h1, h2⟩ := hb
  obtain ⟨a, ha⟩ := List.mem_iff_getElem?.1 hA
  rw [Front.allocLoc_eq k ha (by omega) (by omega) (Nat.mod_one _) Nat.one_pos fun j' B hB hne => h.admits.apart j' a B A hB ha hne]; rfl

/-- What an admitted map gives: it is well formed, its tensor's first element lies in memory on 16 bytes, its strides are multiples of 16. -/
theorem map_ok (h : Setup k d q) {a : Nat} {base cols rows row head batch : Nat} (hm : (a, q.view base cols rows row head batch) ∈ q.placed) :
    (q.view base cols rows row head batch).Ok ∧ (k.allocLoc 16 base).isSome ∧ base % 16 = 0 ∧ row % 16 = 0 ∧ head % 16 = 0 ∧ batch % 16 = 0 := by
  rw [← h.host.maps] at hm
  obtain ⟨hok, -, hl⟩ := h.admits.maps _ hm
  refine ⟨hok, hl, ?_, ?_⟩
  · by_contra hn
    have : k.allocLoc 16 base = none := by unfold KLaunch.allocLoc; rw [ite_eq_right hn]
    rw [show (q.view base cols rows row head batch).align = 16 from rfl, show (q.view base cols rows row head batch).base = base from rfl, this] at hl; cases hl
  · have := hok.2.2.1
    simp only [Call.view, Tmap.align, List.tail_cons, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, ↓reduceIte] at this
    omega

theorem rank0 (h : Setup k d q) {o : Nat} (ho : o < smBytes) : (env k d t).rank (adr o) = some 0 := by
  have : (env k d t).mapa (adr o) 0 = some (adr o) := h.mapa t (by rw [adr_eq]; have : smBytes = 232448 := rfl; omega)
  unfold Env.rank
  rw [show List.range 32 = 0 :: (List.range 32).tail from rfl, List.find?_cons, this]
  simp

theorem small_heads (h : Setup k d q) {hh bb : Nat} (hb : hh < q.heads ∧ bb < q.batches) : toInt 32 hh = hh ∧ toInt 32 bb = bb := by
  have h1 := h.host.words.2.2.1
  have h2 : q.pairs ≤ q.blocks * q.pairs := Nat.le_mul_of_pos_left _ h.blocks_pos
  have h3 : q.heads ≤ q.pairs := Nat.le_mul_of_pos_left _ (by omega)
  have h4 : q.batches ≤ q.pairs := Nat.le_mul_of_pos_right _ (by omega)
  exact ⟨toInt_small (by omega), toInt_small (by omega)⟩

theorem fp_by {c o : Nat} {l : Loc} : l ∈ by_ c o 16384 ↔ ∃ i ∈ idx, l = sm c (o + spot i.1 i.2.1 i.2.2) := by
  rw [mem_by]
  constructor
  · rintro ⟨p, rfl, h1, h2⟩
    obtain ⟨i, hi, e⟩ := spot_onto (p := p - o) (by omega)
    exact ⟨i, hi, by rw [e]; congr 1; omega⟩
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨h1, h2, h3⟩ := mem_idx.1 hi
    have := spot_lt h1 h2 h3
    exact ⟨_, rfl, by omega, by omega⟩
theorem sm_inj {c o o' : Nat} (h : sm c o = sm c o') : o = o' := by
  rw [sm_eq, sm_eq] at h; simpa using h

/-- A tile of an input: 64 columns from `col`, 128 rows from `row`, which may lie before the first or behind the last. -/
theorem Go.load (h : Setup k d q) {o o' o1 o1' col col' hh hh' bb bb' v1 : Nat} {row : Int} {x : Input} {a a' mbr c0 c1 c2 c3 : Src Reg} (hp : Nat.blt pc 5840 = true)
    (hc : line pc = (none, .cpBulk (.sp .shared) (.sp .global) a a' (.tile [[c0, c1, c2, c3]]) (some mbr) none false)) (ha : opd 0 b a = some (adr o)) (ha' : opd 0 b a' = some (mapAt x.no)) (hm : opd 0 b mbr = some (adr o'))
    (h0 : opd 0 b c0 = some col) (h1 : opd 0 b c1 = some v1) (h2 : opd 0 b c2 = some hh) (h3 : opd 0 b c3 = some bb) (hr : toInt 32 v1 = row) (hcol : col = 0 ∨ col = 64) (hhb : hh < q.heads ∧ bb < q.batches)
    (ho : o + 16384 ≤ smBytes ∧ o % 1024 = 0) (ho' : o' + 8 ≤ smBytes ∧ o' % 8 = 0) (e : o1 = o) (e' : o1' = o') (e0 : col' = col) (e2 : hh' = hh) (e3 : bb' = bb)
    (cont : Go k d q t n (pc + 1) m b F) : Go k d q t (n + 1) pc m b (⟨tt, j, s, .load o1 o1' x col' row hh' bb'⟩ :: F) := by
  subst e e' e0 e2 e3
  obtain ⟨sh1, sh2⟩ := small_heads h hhb
  let mp := q.view (q.start x) (q.cols x) (q.rows x) (q.row x) (q.head x) (q.batch x)
  have hmem : (mapAt x.no, mp) ∈ q.placed := by cases x <;> simp [Call.placed, Call.maps, mapAt, Input.no, mp]
  have htm : (env k d t).tmap (mapAt x.no) = some mp := h.tmap t (by cases x <;> rfl)
  obtain ⟨hok, hbase, b16, r16, h16, bt16⟩ := map_ok h hmem
  have hcols : q.cols x = 120 ∨ q.cols x = 128 := by have := h.host.sizes; cases x <;> simp only [Call.cols] <;> omega
  have hc0 : toInt 32 col' = col' := toInt_small (by omega)
  have hsm : smBytes = 232448 := rfl
  have hbytes := view_bytes (q.start x) (q.cols x) (q.rows x) (q.row x) (q.head x) (q.batch x) (col' : Int) row hh' bb' (adr o1) q hok hhb (by
    have a1 : hh' * q.head x % 16 = 0 := Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_left (Nat.dvd_of_mod_eq_zero h16) _)
    have a2 : bb' * q.batch x % 16 = 0 := Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_left (Nat.dvd_of_mod_eq_zero bt16) _)
    rw [Int.toNat_natCast]; omega) (Int.natCast_nonneg _) (by rw [adr_eq]; omega) r16
  let J := ins (q.cols x) (q.rows x) col' row
  let J' := outs_ (q.cols x) (q.rows x) col' row
  let A := gadr (q.start x) (q.row x) (q.head x) (q.batch x) col' row hh' bb'
  have hJ : ∀ i ∈ J, i ∈ idx ∧ (col' : Int) + i.2.1 < q.cols x ∧ 0 ≤ row + i.1 ∧ row + i.1 < q.rows x := fun i hi => by
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hi
    simp only [inb, decide_eq_true_eq] at h2
    exact ⟨h1, h2.2⟩
  have hA : ∀ i, A i = q.rowAt x (row + i.1).toNat hh' bb' + 2 * (col' + i.2.1) + i.2.2 := fun i => by
    simp only [A, gadr, Call.rowAt]; rw [show ((col' : Int) + (i.2.1 : Int)).toNat = col' + i.2.1 by omega]; omega
  have hloc : ∀ i ∈ J, (env k d t).locate (.sp .global) 1 (A i) = some (hostAt k (A i)) := fun i hi => by
    obtain ⟨h1, h2, h3, h4⟩ := hJ i hi
    obtain ⟨-, -, h7⟩ := mem_idx.1 h1
    rw [h.global]
    refine hostAt_of ?_
    rw [hA, Nat.add_assoc]
    exact buffer_at h (KLaunch.Written.buffer (h.host.inputs x (row + i.1).toNat (by omega) hh' hhb.1 bb' hhb.2)) (by omega)
  have hsh : ∀ i ∈ idx, (env k d t).locate (.sp .shared) 1 (adr o1 + spot i.1 i.2.1 i.2.2) = some (sm t.1 (o1 + spot i.1 i.2.1 i.2.2)) := fun i hi => by
    obtain ⟨h1, h2, h3⟩ := mem_idx.1 hi
    have := spot_lt h1 h2 h3
    rw [adr_add]; exact h.own t (.inl rfl) (by omega) (Nat.mod_one _) (Nat.mod_one _)
  have moved : Moved k q t.1 o1 x col' row hh' bb' (J.map fun i => hostAt k (A i)) (J.map fun i => sm t.1 (o1 + spot i.1 i.2.1 i.2.2)) (J'.map fun i => sm t.1 (o1 + spot i.1 i.2.1 i.2.2)) := by
    refine ⟨fun l hl => ?_, fun l => ?_, fun l hl hl' => ?_, fun r e y hr he hy l hl => ?_, fun r e y hr he hy hn => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hl
      obtain ⟨h1, h2, h3, h4⟩ := hJ i hi
      obtain ⟨-, -, h7⟩ := mem_idx.1 h1
      exact ⟨row + i.1, col' + i.2.1, i.2.2, h3, h4, by omega, h7, by rw [← hA, ← h.global t]; exact hloc i hi⟩
    · rw [fp_by]
      constructor
      · rintro (hl | hl) <;> obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hl <;> exact ⟨i, (List.mem_filter.1 hi).1, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        cases hb : inb (q.cols x) (q.rows x) col' row i
        · exact .inr (List.mem_map.2 ⟨i, List.mem_filter.2 ⟨hi, by simp [hb]⟩, rfl⟩)
        · exact .inl (List.mem_map.2 ⟨i, List.mem_filter.2 ⟨hi, hb⟩, rfl⟩)
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hl
      obtain ⟨i', hi', e⟩ := List.mem_map.1 hl'
      obtain ⟨a1, a2⟩ := List.mem_filter.1 hi
      obtain ⟨a1', a2'⟩ := List.mem_filter.1 hi'
      obtain ⟨-, b1, b2⟩ := mem_idx.1 a1
      obtain ⟨-, b1', b2'⟩ := mem_idx.1 a1'
      obtain ⟨c1, c2, c3⟩ := spot_inj b1' b2' b1 b2 (Nat.add_left_cancel (sm_inj e))
      have : i' = i := Prod.ext c1 (Prod.ext c2 c3)
      subst this
      simp [a2] at a2'
    · obtain ⟨s1, s2, s3, -, s5⟩ := hl
      have hi : (r, e, y) ∈ J := List.mem_filter.2 ⟨mem_idx.2 ⟨hr, he, hy⟩, by simp only [inb, decide_eq_true_eq]; omega⟩
      obtain ⟨p, hp⟩ := List.mem_iff_getElem?.1 hi
      refine ⟨p, ?_, ?_⟩
      · rw [List.getElem?_map, hp, Option.map_some]
        have := hloc _ hi
        rw [h.global, hA] at this
        rw [hA]; exact this.symm.trans s5
      · rw [List.getElem?_map, hp]; rfl
    · exact List.mem_map.2 ⟨(r, e, y), List.mem_filter.2 ⟨mem_idx.2 ⟨hr, he, hy⟩, by simp only [inb, Bool.not_eq_true', decide_eq_false_iff_not]; omega⟩, rfl⟩
  have key : ∀ s, At s pc m b → ∀ told pick, Instr.step (env k d t) s told pick (.cpBulk (.sp .shared) (.sp .global) a a' (.tile [[c0, c1, c2, c3]]) (some mbr) none false) =
      some (tileRec (J.map fun i => hostAt k (A i)) (J.map fun i => sm t.1 (o1 + spot i.1 i.2.1 i.2.2)) (mb t.1 o1') (J'.map fun i => sm t.1 (o1 + spot i.1 i.2.1 i.2.2)) 16384 (told.unit 0 1) (told.unit 0 2), s.adv) := fun s hs told pick => by
    have va := hs.kn.opd (h.text t) ha; have va' := hs.kn.opd (h.text t) ha'; have vm := hs.kn.opd (h.text t) hm
    have v0 := hs.kn.opd (h.text t) h0; have v1 := hs.kn.opd (h.text t) h1; have v2 := hs.kn.opd (h.text t) h2; have v3 := hs.kn.opd (h.text t) h3
    have hlm : (env k d t).bytes (.sp .shared) 8 8 (adr o1') = some (mb t.1 o1') := by rw [mb, by_]; exact h.bytesOwn t (.inl rfl) ho'.1 (by decide) ho'.2 (by decide)
    have hcs : ([c0, c1, c2, c3].map fun y => toInt 32 (s.num (env k d t) y)) = [(col' : Int), row, (hh' : Int), (bb' : Int)] := by
      simp only [List.map_cons, List.map_nil, TState.num_of_val v0, TState.num_of_val v1, TState.num_of_val v2, TState.num_of_val v3, hc0, hr, sh1, sh2]
    have st := step_cpTile_some (env := env k d t) (s := s) (dw := .sp .shared) (dst := a) (src := a') (mb := mbr) (cs := [c0, c1, c2, c3]) (m := mp) told pick
      (ls := J.map fun i => hostAt k (A i)) (ld := J.map fun i => sm t.1 (o1 + spot i.1 i.2.1 i.2.2)) (lm := mb t.1 o1') (lf := J'.map fun i => sm t.1 (o1 + spot i.1 i.2.1 i.2.2))
      (by rw [TState.num_of_val va']; exact htm) (by rw [h.global]; exact hbase) rfl (by rw [TState.num_of_val va, h.own t (.inl rfl) (by omega) (al := 128) (by omega) (by decide)]; rfl)
      (by rw [hcs, TState.num_of_val va]; exact hbytes) (by rw [split_from, List.mapM_map]; exact mapM_all hloc)
      (by rw [split_some, List.mapM_map]; exact mapM_all fun i hi => hsh i (List.mem_filter.1 hi).1) (by rw [split_none, List.mapM_map]; exact mapM_all fun i hi => hsh i (List.mem_filter.1 hi).1)
      (by rw [TState.num_of_val vm]; exact hlm) (by rw [TState.num_of_val va, TState.num_of_val vm, rank0 h (by omega), rank0 h (by omega)])
      (by intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [*])
    rw [List.length_map, idx_length] at st
    exact st
  refine .one h hp hc rfl (fun s hs => ⟨.all, .all, _, _, key s hs _ _⟩) fun s r z hs ⟨told, pick, hr⟩ => ?_
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ((key s hs told pick).symm.trans hr))
  exact ⟨.load moved, fun _ => ⟨_, hs.next, cont⟩⟩
/-- A tile of the output. -/
theorem Go.store (h : Setup k d q) {o o1 col col' row hh hh' bb bb' v1 : Nat} {a a' c0 c1 c2 c3 : Src Reg} (hp : Nat.blt pc 5840 = true)
    (hc : line pc = (none, .cpBulk (.sp .global) (.sp .shared) a' a (.tile [[c0, c1, c2, c3]]) none none false)) (ha : opd 0 b a = some (adr o)) (ha' : opd 0 b a' = some (mapAt 3))
    (h0 : opd 0 b c0 = some col) (h1 : opd 0 b c1 = some v1) (h2 : opd 0 b c2 = some hh) (h3 : opd 0 b c3 = some bb) (hr : v1 = row) (hrow : row < 2 ^ 31) (hcol : col = 0 ∨ col = 64) (hhb : hh < q.heads ∧ bb < q.batches)
    (ho : o + 16384 ≤ smBytes ∧ o % 1024 = 0) (e : o1 = o) (e0 : col' = col) (e2 : hh' = hh) (e3 : bb' = bb)
    (cont : Go k d q t n (pc + 1) m b F) : Go k d q t (n + 1) pc m b (⟨tt, j, s, .store o1 col' row hh' bb'⟩ :: F) := by
  subst hr e e0 e2 e3
  obtain ⟨sh1, sh2⟩ := small_heads h hhb
  let mp := q.view q.out q.dimV q.queries (q.heads * (2 * q.dimV)) (2 * q.dimV) (q.queries * (q.heads * (2 * q.dimV)))
  have hmem : (mapAt 3, mp) ∈ q.placed := by simp [Call.placed, Call.maps, mapAt, mp]
  have htm : (env k d t).tmap (mapAt 3) = some mp := h.tmap t rfl
  obtain ⟨hok, hbase, b16, r16, h16, bt16⟩ := map_ok h hmem
  have hcols : q.dimV = 120 ∨ q.dimV = 128 := by have := h.host.sizes; omega
  have hc0 : toInt 32 col' = col' := toInt_small (by omega)
  have hr0 : toInt 32 v1 = v1 := toInt_small hrow
  have hsm : smBytes = 232448 := rfl
  have hbytes := view_bytes q.out q.dimV q.queries (q.heads * (2 * q.dimV)) (2 * q.dimV) (q.queries * (q.heads * (2 * q.dimV))) (col' : Int) (v1 : Int) hh' bb' (adr o1) q hok hhb (by
    have a1 : hh' * (2 * q.dimV) % 16 = 0 := Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_left (Nat.dvd_of_mod_eq_zero h16) _)
    have a2 : bb' * (q.queries * (q.heads * (2 * q.dimV))) % 16 = 0 := Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_left (Nat.dvd_of_mod_eq_zero bt16) _)
    rw [Int.toNat_natCast]; omega) (Int.natCast_nonneg _) (by rw [adr_eq]; omega) r16
  let J := ins q.dimV q.queries col' v1
  let A := gadr q.out (q.heads * (2 * q.dimV)) (2 * q.dimV) (q.queries * (q.heads * (2 * q.dimV))) col' v1 hh' bb'
  have hJ : ∀ i ∈ J, i ∈ idx ∧ col' + i.2.1 < q.dimV ∧ v1 + i.1 < q.queries := fun i hi => by
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hi
    simp only [inb, decide_eq_true_eq] at h2
    exact ⟨h1, by omega, by omega⟩
  have hA : ∀ i, A i = outB q hh' bb' (v1 + i.1) (col' + i.2.1) i.2.2 := fun i => by
    simp only [A, gadr, outB]; rw [show ((col' : Int) + (i.2.1 : Int)).toNat = col' + i.2.1 by omega, show ((v1 : Int) + (i.1 : Int)).toNat = v1 + i.1 by omega]; ring
  have hloc : ∀ i ∈ J, (env k d t).locate (.sp .global) 1 (A i) = some (hostAt k (A i)) := fun i hi => by
    obtain ⟨h1, h2, h3⟩ := hJ i hi
    obtain ⟨-, -, h7⟩ := mem_idx.1 h1
    rw [h.global]
    refine hostAt_of ?_
    have lt : 2 * (((bb' * q.queries + (v1 + i.1)) * q.heads + hh') * q.dimV + (col' + i.2.1)) + i.2.2 < q.outSize := by
      have e1 : (bb' + 1) * q.queries ≤ q.batches * q.queries := Nat.mul_le_mul_right _ hhb.2
      have e2 : (bb' * q.queries + (v1 + i.1) + 1) * q.heads ≤ q.batches * q.queries * q.heads := Nat.mul_le_mul_right _ (by rw [Nat.add_one_mul] at e1; omega)
      have e3 : ((bb' * q.queries + (v1 + i.1)) * q.heads + hh' + 1) * q.dimV ≤ q.batches * q.queries * q.heads * q.dimV := Nat.mul_le_mul_right _ (by rw [Nat.add_one_mul] at e2; omega)
      rw [Nat.add_one_mul] at e3
      rw [show q.outSize = 2 * (q.batches * q.queries * q.heads * q.dimV) by unfold Call.outSize; ring]; omega
    rw [hA, outB, Nat.add_assoc]
    exact buffer_at h h.host.outputs.1 lt
  have hsh : ∀ i ∈ idx, (env k d t).locate (.sp .shared) 1 (adr o1 + spot i.1 i.2.1 i.2.2) = some (sm t.1 (o1 + spot i.1 i.2.1 i.2.2)) := fun i hi => by
    obtain ⟨h1, h2, h3⟩ := mem_idx.1 hi
    have := spot_lt h1 h2 h3
    rw [adr_add]; exact h.own t (.inl rfl) (by omega) (Nat.mod_one _) (Nat.mod_one _)
  have inJ : ∀ {r e y : Nat}, r < 128 → e < 64 → y < 2 → v1 + r < q.queries → col' + e < q.dimV → (r, e, y) ∈ J := fun hr he hy h1 h2 => List.mem_filter.2 ⟨mem_idx.2 ⟨hr, he, hy⟩, by simp only [inb, decide_eq_true_eq]; omega⟩
  have hDst : ∀ i ∈ J, k.allocLoc 1 (outB q hh' bb' (v1 + i.1) (col' + i.2.1) i.2.2) = some (hostAt k (A i)) := fun i hi => by rw [← hA, ← h.global t]; exact hloc i hi
  have laid : Laid k q t.1 o1 col' v1 hh' bb' (J.map fun i => sm t.1 (o1 + spot i.1 i.2.1 i.2.2)) (J.map fun i => hostAt k (A i)) := by
    refine ⟨fun l hl => ?_, fun l => ⟨fun hl => ?_, ?_⟩, by simp, fun r e y hr he hy l hl => ?_, ?_, ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hl
      exact fp_by.2 ⟨i, (hJ i hi).1, rfl⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hl
      obtain ⟨h1, h2, h3⟩ := hJ i hi
      obtain ⟨h5, h6, h7⟩ := mem_idx.1 h1
      exact ⟨i.1, i.2.1, i.2.2, h5, h6, h7, h3, h2, h7, hDst i hi⟩
    · rintro ⟨r, e, y, hr, he, hy, h1, h2, -, h4⟩
      have hi := inJ hr he hy h1 h2
      exact List.mem_map.2 ⟨_, hi, Option.some.inj ((hDst _ hi).symm.trans h4)⟩
    · obtain ⟨h1, h2, -, h4⟩ := hl
      have hi := inJ hr he hy h1 h2
      obtain ⟨p, hp⟩ := List.mem_iff_getElem?.1 hi
      exact ⟨p, by rw [List.getElem?_map, hp, Option.map_some]; exact (hDst _ hi).symm.trans h4, by rw [List.getElem?_map, hp]; rfl⟩
    · refine List.Nodup.map_on (fun i hi j hj e => ?_) (idx_nodup.filter _)
      have := KLaunch.allocLoc_inj (hDst i hi) (e ▸ hDst j hj)
      obtain ⟨h1, h2, h3⟩ := hJ i hi
      obtain ⟨h1', h2', h3'⟩ := hJ j hj
      obtain ⟨-, -, h7⟩ := mem_idx.1 h1
      obtain ⟨-, -, h7'⟩ := mem_idx.1 h1'
      unfold outB at this
      have a1 : ((bb' * q.queries + (v1 + i.1)) * q.heads + hh') * q.dimV + (col' + i.2.1) = ((bb' * q.queries + (v1 + j.1)) * q.heads + hh') * q.dimV + (col' + j.2.1) := by omega
      have b1 := congrArg (· / q.dimV) a1
      have b2 := congrArg (· % q.dimV) a1
      simp only [Nat.mul_comm _ q.dimV, Nat.mul_add_mod, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h2'] at b2
      simp only [Nat.mul_comm _ q.dimV, Nat.mul_add_div (show 0 < q.dimV by omega), Nat.div_eq_of_lt h2, Nat.div_eq_of_lt h2', Nat.add_zero] at b1
      have b3 := Nat.eq_of_mul_eq_mul_right (show 0 < q.heads by omega) (Nat.add_right_cancel b1)
      exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))
    · have e0 : J = idx.filter fun i => decide (v1 + i.1 < q.queries ∧ col' + i.2.1 < q.dimV) := List.filter_congr fun i _ => by simp only [inb, decide_eq_decide]; omega
      dsimp only; rw [← e0]
      exact ⟨rfl, by rw [List.map_map]; exact List.map_congr_left fun i hi => (hDst i hi).symm⟩
  have key : ∀ s, At s pc m b → ∀ told pick, Instr.step (env k d t) s told pick (.cpBulk (.sp .global) (.sp .shared) a' a (.tile [[c0, c1, c2, c3]]) none none false) =
      some (storeRec (J.map fun i => sm t.1 (o1 + spot i.1 i.2.1 i.2.2)) (J.map fun i => hostAt k (A i)) (told.unit 0 1), s.adv) := fun s hs told pick => by
    have va := hs.kn.opd (h.text t) ha; have va' := hs.kn.opd (h.text t) ha'
    have v0 := hs.kn.opd (h.text t) h0; have v1' := hs.kn.opd (h.text t) h1; have v2 := hs.kn.opd (h.text t) h2; have v3 := hs.kn.opd (h.text t) h3
    have hcs : ([c0, c1, c2, c3].map fun y => toInt 32 (s.num (env k d t) y)) = [(col' : Int), (v1 : Int), (hh' : Int), (bb' : Int)] := by
      simp only [List.map_cons, List.map_nil, TState.num_of_val v0, TState.num_of_val v1', TState.num_of_val v2, TState.num_of_val v3, hc0, hr0, sh1, sh2]
    exact step_cpTileStore_some (env := env k d t) (s := s) (dst := a') (src := a) (cs := [c0, c1, c2, c3]) (m := mp) told pick
      (by rw [TState.num_of_val va']; exact htm) (by rw [h.global]; exact hbase) rfl (by rw [TState.num_of_val va, h.own t (.inl rfl) (by omega) (al := 128) (by omega) (by decide)]; rfl) rfl
      (by intro y hy; have := List.mem_map_of_mem (f := fun y => toInt 32 (s.num (env k d t) y)) hy; rw [hcs] at this; simp only [List.mem_cons, List.not_mem_nil, or_false] at this; omega)
      (by
        rw [hcs]
        change (decide (min (q.dimV - (((col' : Int) / 1).toNat)) 64 * 2 % 16 = 0)) = true
        rw [decide_eq_true_eq]; omega)
      (by rw [hcs, TState.num_of_val va]; exact hbytes) (by rw [split_to, List.mapM_map]; exact mapM_all fun i hi => hsh i (List.mem_filter.1 hi).1)
      (by rw [split_from, List.mapM_map]; exact mapM_all hloc)
      (by intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [*])
  refine .one h hp hc rfl (fun s hs => ⟨.all, .all, _, _, key s hs _ _⟩) fun s r z hs ⟨told, pick, hr⟩ => ?_
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ((key s hs told pick).symm.trans hr))
  exact ⟨.store laid, fun _ => ⟨_, hs.next, cont⟩⟩
end Lachesis.FA4Causal
