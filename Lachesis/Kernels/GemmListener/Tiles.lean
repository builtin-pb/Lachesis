import Kernels.GemmListener.Products
import Proofs.Kit.Copy

/-! # The bytes of a tile

A tile is 8,192 bytes of a block's shared memory; byte `u` in the order in which the map numbers them has its place there, swizzled, and its place in the array, unless it lies outside.
-/

namespace Lachesis.GemmListener
open Front Flow

variable {k : KLaunch} {d : KDecoded} {t : Thread k}

/-- The swizzle over `S` rows of 128 bytes. -/
def swz (S u : Nat) : Nat := u ^^^ u / 128 % S * 16

theorem swz_row {S : Nat} (hS : S = 8 ∨ S = 4) (u : Nat) : swz S u / 128 = u / 128 ∧ swz S (swz S u) = u := by
  have ht : u / 128 % S * 16 < 128 := by rcases hS with rfl | rfl <;> omega
  have e : swz S u = 128 * (u / 128) + (u % 128 ^^^ u / 128 % S * 16) := by
    conv_lhs => rw [swz, show u = 128 * (u / 128) + u % 128 by omega, xor_low (Nat.mod_lt _ (by decide)) (by rw [show (128 * (u / 128) + u % 128) / 128 = u / 128 by omega]; exact ht), show (128 * (u / 128) + u % 128) / 128 = u / 128 by omega]
  have hlt : u % 128 ^^^ u / 128 % S * 16 < 2 ^ 7 := Nat.xor_lt_two_pow (Nat.mod_lt _ (by decide)) ht
  have e1 : swz S u / 128 = u / 128 := by omega
  refine ⟨e1, ?_⟩
  rw [swz, e1, swz]; exact Nat.xor_xor_cancel_right ..

theorem swz_add {S A u : Nat} (hS : S = 8 ∨ S = 4) (hA : A % 128 = 0 ∧ A / 128 % S = 0) : swz S (A + u) = A + swz S u := by
  have ht : u / 128 % S * 16 < 128 := by rcases hS with rfl | rfl <;> omega
  have e1 : (A + u) / 128 % S = u / 128 % S := by rcases hS with rfl | rfl <;> omega
  unfold swz; rw [e1]
  generalize u / 128 % S * 16 = t at ht
  rw [show A + u = 128 * (A / 128 + u / 128) + u % 128 by omega, xor_low (Nat.mod_lt _ (by decide)) ht]
  conv_rhs => rw [show u = 128 * (u / 128) + u % 128 by omega, xor_low (Nat.mod_lt _ (by decide)) ht]
  omega

theorem spot_swz (a : Arr) (q1 q0 e : Nat) : a.spot q1 q0 e = swz a.turn (q1 * (a.box.1 * a.elem) + q0 * a.elem + e) := rfl

/-- Two loops, one in the other, are one. -/
theorem range_grid {α : Type} {B0 : Nat} (f : Nat → Nat → α) : ∀ B1, ((List.range B1).flatMap fun q1 => (List.range B0).map fun q0 => f q1 q0) = (List.range (B1 * B0)).map fun i => f (i / B0) (i % B0)
  | 0 => by simp
  | B1 + 1 => by
    rw [List.range_succ, List.flatMap_append, range_grid f B1, Nat.succ_mul, List.range_add, List.map_append, List.map_map]
    refine congrArg _ ?_
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine List.map_congr_left fun j hj => ?_
    have hj := List.mem_range.1 hj
    simp only [Function.comp, show (B1 * B0 + j) / B0 = B1 by rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj]; rfl, show (B1 * B0 + j) % B0 = j by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]]

/-- The arrays that tiles are copied from or to. -/
def Arr.Tiled (a : Arr) : Prop := a = .tokens ∨ a = .weight ∨ a = .out

/-- An array's map, and where it stands in the parameter. -/
def Arr.map (k : KLaunch) : Arr → Tmap | .out => outMap k (Arr.out.addr k) | a => operandMap k (a.addr k) (a.lines k)

/-- The place in the array of byte `u` of the tile at `x`, `y`, `z`. -/
def Arr.from_ (k : KLaunch) (a : Arr) (x y z : Int) (u : Nat) : Option Nat :=
  let i := u / a.elem; let q1 := i / a.box.1; let q0 := i % a.box.1
  if (0 ≤ x + q0 ∧ x + q0 < a.wide k) ∧ (0 ≤ y + q1 ∧ y + q1 < a.lines k) ∧ z = 0 then some (a.addr k + ((x + q0).toNat * a.elem + (y + q1).toNat * (a.elem * a.wide k)) + u % a.elem) else none

theorem Arr.nums {a : Arr} (ha : a.Tiled) : a.box.2 * a.box.1 * a.elem = 8192 ∧ (a.elem = 1 ∨ a.elem = 2) ∧ (a.turn = 8 ∨ a.turn = 4) := by rcases ha with rfl | rfl | rfl <;> decide

/-- **A tile's bytes, in their order**: each with its place in the array and its place from `sh` on. -/
theorem tile_bytes (h : Setup k d) {a : Arr} (ha : a.Tiled) (hok : (a.map k).Ok) {x y z : Int} {sh : Nat} (hx : x % 32 = 0 ∧ (a ≠ .out → x % 128 = 0)) :
    (a.map k).bytes [x, y, z] sh = some ((List.range 8192).map fun u => (a.from_ k x y z u, swz a.turn (sh + u))) := by
  obtain ⟨hb, -, -⟩ := Arr.nums ha
  have hN := h.host.columns.2.2; have hK := h.host.depth.2
  have hal : (16 : Nat) ∣ a.addr k := h.host.aligned.1 a (by rcases ha with rfl | rfl | rfl <;> simp)
  have key {cols elem box0 rows pitch box1 span base : Nat} (he : elem = 1 ∨ elem = 2) (h0 : 0 < box0) (hW : box0 * elem = span ∧ (span = 128 ∨ span = 64)) (hn : box1 * box0 * elem = 8192)
      (ok : ({ base, axes := [⟨cols, elem, box0, 1⟩, ⟨rows, pitch, box1, 1⟩, ⟨1, 0, 1, 1⟩], span, atom := 16 } : Tmap).Ok) (al : ((base : Int) + (x * elem + y * pitch)) % 16 = 0) :
      ({ base, axes := [⟨cols, elem, box0, 1⟩, ⟨rows, pitch, box1, 1⟩, ⟨1, 0, 1, 1⟩], span, atom := 16 } : Tmap).bytes [x, y, z] sh =
        some ((List.range 8192).map fun u => (if (0 ≤ x + (u / elem % box0 : Nat) ∧ x + (u / elem % box0 : Nat) < cols) ∧ (0 ≤ y + (u / elem / box0 : Nat) ∧ y + (u / elem / box0 : Nat) < rows) ∧ z = 0 then
          some (base + ((x + (u / elem % box0 : Nat)).toNat * elem + (y + (u / elem / box0 : Nat)).toNat * pitch) + u % elem) else none, swz (span / 16) (sh + u))) := by
    generalize hm : ({ base, axes := [⟨cols, elem, box0, 1⟩, ⟨rows, pitch, box1, 1⟩, ⟨1, 0, 1, 1⟩], span, atom := 16 } : Tmap) = m at ok ⊢
    have hpitch : m.pitch = span := by subst hm; simp [Tmap.pitch, hW.1]
    have e0 : (guard (([x, y, z].headD 0) % (m.pack : Int) = 0 ∧ (m.pad = 0 ∨ ([x, y, z].headD 0) % 128 = 0)) : Option Unit) = some () := ite_eq_left ⟨by subst hm; simp, .inl (by subst hm; rfl)⟩
    have e1 : [x, y, z].modifyHead (· / (m.pack : Int)) = [x, y, z] := by subst hm; simp
    have e2 : m.axes = [⟨cols, elem, box0, 1⟩, ⟨rows, pitch, box1, 1⟩, ⟨1, 0, 1, 1⟩] := by subst hm; rfl
    have e3 : m.base = base ∧ m.span = span ∧ m.atom = 16 ∧ m.pad = 0 := by subst hm; exact ⟨rfl, rfl, rfl, rfl⟩
    unfold Tmap.bytes
    simp only [Option.bind_eq_bind]
    rw [show m.axes.head? = some ⟨cols, elem, box0, 1⟩ by rw [e2]; rfl, Option.bind_some, e0, Option.bind_some, e1]
    rw [show (guard (m.Ok ∧ [x, y, z].length = m.axes.length ∧ ((m.base : Int) + (([x, y, z].zip m.axes).map fun (c, a) => c * a.stride).sum) % 16 = 0) : Option Unit) = some () from ite_eq_left ⟨ok, by rw [e2]; rfl, by
      rw [e2, e3.1]; simpa using al⟩, Option.bind_some]
    refine congrArg some ?_
    rw [e2]
    simp only [List.foldr_cons, List.foldr_nil, Nat.add_sub_cancel, Nat.div_one, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_map, show List.range 1 = [0] from rfl, List.map_cons, List.map_nil]
    rw [range_grid (fun q1 q0 => [q0, q1, 0]) box1]
    have zi (n : Nat) (f : Nat → List Nat) : ((List.range n).map f).zipIdx = (List.range n).map fun i => (f i, i) := by
      apply List.ext_getElem?; intro i
      by_cases hi : i < n <;> simp [List.getElem?_zipIdx, List.getElem?_range, hi]
    rw [zi, List.flatMap_map]
    let F := fun i b => ((if (0 ≤ x + (i % box0 : Nat) ∧ x + (i % box0 : Nat) < cols) ∧ (0 ≤ y + (i / box0 : Nat) ∧ y + (i / box0 : Nat) < rows) ∧ z = 0 then
          some (base + ((x + (i % box0 : Nat)).toNat * elem + (y + (i / box0 : Nat)).toNat * pitch) + b) else none, swz (span / 16) (sh + (i * elem + b))) : Option Nat × Nat)
    refine Eq.trans (b := (List.range (box1 * box0)).flatMap fun i => (List.range elem).map fun b => F i b) (List.flatMap_congr fun i _ => List.map_congr_left fun b _ => ?_) ?_
    · simp only [F, e3.1, e3.2.1, e3.2.2.1, e3.2.2.2, hpitch, List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true, List.sum_cons, List.sum_nil, Nat.mul_one, Nat.mul_zero, Nat.add_zero]
      refine Prod.ext ?_ ?_
      · have hz : (0 ≤ z + ((0 : Nat) : Int) ∧ z + ((0 : Nat) : Int) < ((1 : Nat) : Int)) ↔ z = 0 := by omega
        simp only [Bool.and_eq_true, decide_eq_true_eq, hz]
        split <;> simp
      · have : i / box0 * span + i % box0 * elem = i * elem := by
          rw [← hW.1, ← Nat.mul_assoc, ← Nat.add_mul, Nat.mul_comm, Nat.mul_comm (i / box0), Nat.div_add_mod, Nat.mul_comm]
        simp only [swz]
        rw [show sh + i / box0 * span + i % box0 * elem + b = sh + (i * elem + b) by omega]
    · rw [range_grid F, hn]
      refine List.map_congr_left fun u _ => ?_
      simp only [F]
      rw [Nat.div_add_mod' u elem]
  obtain ⟨n, hN⟩ := hN; obtain ⟨m, hK⟩ := hK
  have e1 : (16 : Int) ∣ y * (1 * (K k : Int)) := ⟨y * m, by rw [hK]; push_cast; ring⟩
  have e2 : (16 : Int) ∣ y * (2 * (N k : Int)) := ⟨y * (2 * n), by rw [hN]; push_cast; ring⟩
  rcases ha with rfl | rfl | rfl
  · have := hx.2 (by decide)
    simpa only [Arr.map, Arr.from_, operandMap, Arr.elem, Arr.box, Arr.wide, Arr.lines, Arr.turn, Nat.one_mul] using key (cols := K k) (elem := 1) (box0 := 128) (rows := M k) (pitch := 1 * K k) (box1 := 64) (span := 128) (base := Arr.tokens.addr k) (.inl rfl) (by decide) ⟨rfl, .inl rfl⟩ rfl (by rw [Nat.one_mul]; exact hok) (by push_cast; omega)
  · have := hx.2 (by decide)
    simpa only [Arr.map, Arr.from_, operandMap, Arr.elem, Arr.box, Arr.wide, Arr.lines, Arr.turn, Nat.one_mul] using key (cols := K k) (elem := 1) (box0 := 128) (rows := N k) (pitch := 1 * K k) (box1 := 64) (span := 128) (base := Arr.weight.addr k) (.inl rfl) (by decide) ⟨rfl, .inl rfl⟩ rfl (by rw [Nat.one_mul]; exact hok) (by push_cast; omega)
  · refine Eq.trans ?_ ((key (cols := N k) (elem := 2) (box0 := 32) (rows := M k) (pitch := 2 * N k) (box1 := 128) (span := 64) (base := Arr.out.addr k) (.inr rfl) (by decide) ⟨rfl, .inr rfl⟩ rfl hok (by push_cast; omega)).trans ?_) <;> rfl

/-! ## What a tile's list says -/

/-- The list of a tile's bytes. -/
def tileList (k : KLaunch) (a : Arr) (x y z : Int) (sh : Nat) : List (Option Nat × Nat) := (List.range 8192).map fun u => (a.from_ k x y z u, swz a.turn (sh + u))

theorem tile_list (h : Setup k d) {a : Arr} (ha : a.Tiled) (hok : (a.map k).Ok) {x y z : Int} {sh : Nat} (hx : x % 32 = 0 ∧ (a ≠ .out → x % 128 = 0)) : (a.map k).bytes [x, y, z] sh = some (tileList k a x y z sh) ∧ (tileList k a x y z sh).length = 8192 :=
  ⟨tile_bytes h ha hok hx, by simp [tileList]⟩

variable {a : Arr} {x y z r o : Nat}

theorem swz_inj {S u v : Nat} (hS : S = 8 ∨ S = 4) (h : swz S u = swz S v) : u = v := by rw [← (swz_row hS u).2, h, (swz_row hS v).2]

/-- Where `o` begins 1,024 bytes the swizzle stays with the offset. -/
theorem swz_adr (ha : a.Tiled) (ho : (1024 + o) % (128 * a.turn) = 0) (u : Nat) : swz a.turn (adr r o + u) = adr r (o + swz a.turn u) := by
  have hS := (Arr.nums ha).2.2
  rw [swz_add hS (by rw [adr_eq]; rcases hS with h | h <;> rw [h] at ho ⊢ <;> omega), adr_add]
theorem swz_lt {S u : Nat} (hS : S = 8 ∨ S = 4) (h : u < 8192) : swz S u < 8192 := by have := (swz_row hS u).1; omega

/-- The rows and numbers of a tile, counted through. -/
theorem from_eq (ha : a.Tiled) {q1 q0 e : Nat} (h0 : q0 < a.box.1) (he : e < a.elem) {X Y : Int} (hX : 0 ≤ X) (hY : ((0 ≤ Y + q1) ∧ (Y + q1).toNat = y + q1) ∨ Y + q1 < 0 ∧ a.lines k ≤ y + q1) (hx : X = x) :
    (a.from_ k X Y z (q1 * (a.box.1 * a.elem) + q0 * a.elem + e)).bind (k.allocLoc 1) = a.at k x y z q1 q0 e := by
  subst hx
  have e1 : (q1 * (a.box.1 * a.elem) + q0 * a.elem + e) / a.elem = q1 * a.box.1 + q0 := by
    rw [← Nat.mul_assoc, ← Nat.add_mul, Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt he, Nat.add_zero]
  have e2 : (q1 * (a.box.1 * a.elem) + q0 * a.elem + e) % a.elem = e := by
    rw [← Nat.mul_assoc, ← Nat.add_mul, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt he]
  have e3 : (q1 * a.box.1 + q0) / a.box.1 = q1 := by rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h0, Nat.add_zero]
  have e4 : (q1 * a.box.1 + q0) % a.box.1 = q0 := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h0]
  unfold Arr.from_ Arr.at
  simp only [e1, e2, e3, e4]
  by_cases h1 : x + q0 < a.wide k ∧ y + q1 < a.lines k ∧ z = 0
  · rw [ite_eq_left h1, ite_eq_left (by omega), Option.bind_some]
    congr 1
    rw [show ((x : Int) + q0).toNat = x + q0 by omega, show (Y + q1).toNat = y + q1 by omega]; ring
  · rw [ite_eq_right h1, ite_eq_right (by omega)]; rfl

/-! ## The two parts of a tile: inside the array and outside -/

/-- A byte of an array is there, and one of the input arrays is the host's. -/
theorem Setup.byteAt (h : Setup k d) {a : Arr} {g : Nat} (hg : a.addr k ≤ g ∧ g < a.addr k + a.size k) : ∃ l, k.allocLoc 1 g = some l ∧ (a ≠ .out → Given k d l) := by
  have hb : k.Buffer (a.addr k) (a.size k) := by
    by_cases ha : a = .out
    · subst ha; exact h.host.output
    · exact KLaunch.Written.buffer (h.host.written a ha)
  obtain ⟨l, hl, -, _, _, rfl⟩ := h.allocAt hb hg.1 (al := 1) (by omega) Nat.one_pos (Nat.mod_one _)
  refine ⟨_, hl, fun ha => ⟨⟨_, _, rfl⟩, ?_, fun j hj e => ?_⟩⟩
  · obtain ⟨x, hx⟩ := KLaunch.Written.holds (h.host.written a ha) (q := g) (k := 1) hg.1 (by omega)
    exact ⟨_, KLaunch.Holds.init h.admits hx (j := 0) Nat.one_pos (by rw [Nat.add_zero]; exact hl)⟩
  · have e := KLaunch.allocLoc_inj hl e
    rcases h.host.apart a ha with h | h <;> omega

theorem from_in (ha : a.Tiled) {X Y Z : Int} {u g : Nat} (hg : a.from_ k X Y Z u = some g) : a.addr k ≤ g ∧ g < a.addr k + a.size k := by
  unfold Arr.from_ at hg
  simp only at hg
  split at hg
  · rename_i hc
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, -⟩ := hc
    cases hg
    have he : u % a.elem < a.elem := Nat.mod_lt _ (by rcases (Arr.nums ha).2.1 with h | h <;> omega)
    have g1 := Nat.mul_le_mul_right a.elem (show (X + (u / a.elem % a.box.1 : Nat)).toNat + 1 ≤ a.wide k by omega)
    have g2 := Nat.mul_le_mul_right (a.elem * a.wide k) (show (Y + (u / a.elem / a.box.1 : Nat)).toNat + 1 ≤ a.lines k by omega)
    have g3 : a.size k = a.lines k * (a.elem * a.wide k) := by rcases ha with rfl | rfl | rfl <;> simp only [Arr.size, Arr.lines, Arr.elem, Arr.wide] <;> ring
    rw [Nat.add_mul, Nat.one_mul] at g1 g2
    rw [Nat.mul_comm (a.wide k)] at g1
    rw [g3]; omega
  · cases hg

/-- The numbers of the bytes inside, and outside. -/
def ins (k : KLaunch) (a : Arr) (X Y Z : Int) : List Nat := (List.range 8192).filter fun u => (a.from_ k X Y Z u).isSome
def outs (k : KLaunch) (a : Arr) (X Y Z : Int) : List Nat := (List.range 8192).filter fun u => (a.from_ k X Y Z u).isNone

variable {X Y Z : Int} {sh : Nat}

theorem mem_ins {u : Nat} : u ∈ ins k a X Y Z ↔ u < 8192 ∧ (a.from_ k X Y Z u).isSome := by simp [ins]
theorem mem_outs {u : Nat} : u ∈ outs k a X Y Z ↔ u < 8192 ∧ a.from_ k X Y Z u = none := by simp [outs]
theorem tile_ins : (tileList k a X Y Z sh).filter (·.1.isSome) = (ins k a X Y Z).map fun u => (a.from_ k X Y Z u, swz a.turn (sh + u)) := by unfold tileList ins; rw [List.filter_map]; rfl
theorem tile_outs : (tileList k a X Y Z sh).filter (·.1.isNone) = (outs k a X Y Z).map fun u => (a.from_ k X Y Z u, swz a.turn (sh + u)) := by unfold tileList outs; rw [List.filter_map]; rfl

/-- The array's bytes in a tile, by their numbers. -/
def arrFp (k : KLaunch) (a : Arr) (X Y Z : Int) : Fp := (ins k a X Y Z).map fun u => ((a.from_ k X Y Z u).bind (k.allocLoc 1)).getD default
/-- The bytes of the block `c` from `o` on that hold the numbers `us` of a tile. -/
def smFp (a : Arr) (c o : Nat) (us : List Nat) : Fp := us.map fun u => sm c (o + swz a.turn u)

theorem arr_get (h : Setup k d) (ha : a.Tiled) {u : Nat} (hu : (a.from_ k X Y Z u).isSome) : ∃ l, (a.from_ k X Y Z u).bind (k.allocLoc 1) = some l ∧ (a ≠ .out → Given k d l) := by
  obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 hu
  obtain ⟨l, hl, hl'⟩ := h.byteAt (from_in ha hg)
  exact ⟨l, by rw [hg]; exact hl, hl'⟩
theorem arr_fp (h : Setup k d) (ha : a.Tiled) : ((tileList k a X Y Z sh).filterMap (·.1)).mapM ((env k d t).locate (.sp .global) 1) = some (arrFp k a X Y Z) := by
  rw [← filterMap_filter_isSome, tile_ins, List.filterMap_map]
  have e : (ins k a X Y Z).filterMap ((fun p : Option Nat × Nat => p.1) ∘ fun u => (a.from_ k X Y Z u, swz a.turn (sh + u))) = (ins k a X Y Z).map fun u => (a.from_ k X Y Z u).getD 0 := by
    rw [← List.filterMap_eq_map]
    refine List.filterMap_congr rfl fun u hu => ?_
    obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 (mem_ins.1 hu).2
    simp [hg]
  rw [e, List.mapM_map]
  refine mapM_all fun u hu => ?_
  obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 (mem_ins.1 hu).2
  obtain ⟨l, hl, -⟩ := arr_get h ha (mem_ins.1 hu).2
  simp only [Function.comp, h.global, hg, Option.getD_some, Option.bind_some] at hl ⊢
  rw [hl]; rfl

theorem sm_fp (h : Setup k d) (ha : a.Tiled) {w : Win} {ad : Nat → Option Nat} {c ρ r : Nat} (hr : r < 4) (ho : o + 8192 ≤ smBytes ∧ (1024 + o) % (128 * a.turn) = 0) (hc : c = bl k t.1 r)
    (had : ∀ v < smBytes, (ad (adr ρ v)).bind ((env k d t).locate w 1) = some (sm c v)) {us : List Nat} (hu : ∀ u ∈ us, u < 8192) :
    (us.map fun u => (a.from_ k X Y Z u, swz a.turn (adr ρ o + u))).mapM (fun p => (ad p.2).bind ((env k d t).locate w 1)) = some (smFp a c o us) := by
  rw [List.mapM_map]
  refine mapM_all fun u hu' => ?_
  simp only [Function.comp]
  have := swz_lt (Arr.nums ha).2.2 (hu u hu')
  rw [swz_adr ha ho.2, had _ (by omega)]

theorem mem_smFp (ha : a.Tiled) {c : Nat} {l : Loc} : l ∈ smFp a c o (ins k a X Y Z) ∨ l ∈ smFp a c o (outs k a X Y Z) ↔ l ∈ by_ c o 8192 := by
  have hS := (Arr.nums ha).2.2
  simp only [smFp, List.mem_map, mem_ins, mem_outs, mem_by]
  constructor
  · rintro (⟨u, ⟨hu, -⟩, rfl⟩ | ⟨u, ⟨hu, -⟩, rfl⟩) <;> exact ⟨_, rfl, by omega, by have := swz_lt hS hu; omega⟩
  · rintro ⟨p, rfl, h1, h2⟩
    have e : o + swz a.turn (swz a.turn (p - o)) = p := by rw [(swz_row hS _).2]; omega
    have hlt := swz_lt hS (show p - o < 8192 by omega)
    cases hf : a.from_ k X Y Z (swz a.turn (p - o)) with
    | some g => exact .inl ⟨_, ⟨hlt, by rw [hf]; rfl⟩, by rw [e]⟩
    | none => exact .inr ⟨_, ⟨hlt, hf⟩, by rw [e]⟩
theorem smFp_apart (ha : a.Tiled) {c : Nat} {l : Loc} (h : l ∈ smFp a c o (ins k a X Y Z)) : l ∉ smFp a c o (outs k a X Y Z) := by
  intro h'
  simp only [smFp, List.mem_map, mem_ins, mem_outs] at h h'
  obtain ⟨u, ⟨-, h1⟩, rfl⟩ := h; obtain ⟨v, ⟨-, h2⟩, e⟩ := h'
  have := swz_inj (Arr.nums ha).2.2 (Nat.add_left_cancel (sm_inj e).2)
  subst this; rw [h2] at h1; cases h1
/-- Where number `u` stands in the two lists of bytes, and nowhere else. -/
theorem fp_at (h : Setup k d) (ha : a.Tiled) {c u : Nat} {l : Loc} (hu : u < 8192) (hl : (a.from_ k X Y Z u).bind (k.allocLoc 1) = some l) :
    ∃ p : Nat, (arrFp k a X Y Z)[p]? = some l ∧ (smFp a c o (ins k a X Y Z))[p]? = some (sm c (o + swz a.turn u)) ∧ ∀ p' : Nat, (smFp a c o (ins k a X Y Z))[p']? = some (sm c (o + swz a.turn u)) → p' = p := by
  have hs : (a.from_ k X Y Z u).isSome := by cases hf : a.from_ k X Y Z u <;> simp [hf] at hl ⊢
  obtain ⟨p, hp⟩ := List.mem_iff_getElem?.1 (mem_ins.2 ⟨hu, hs⟩)
  refine ⟨p, by simp [arrFp, hp, hl], by simp [smFp, hp], fun p' h' => ?_⟩
  simp only [smFp, List.getElem?_map, Option.map_eq_some_iff] at h'
  obtain ⟨v, hv, e⟩ := h'
  have := swz_inj (Arr.nums ha).2.2 (Nat.add_left_cancel (sm_inj e).2)
  subst this
  have nd : (ins k a X Y Z).Nodup := List.Nodup.filter _ List.nodup_range
  obtain ⟨h1, e1⟩ := List.getElem?_eq_some_iff.1 hp; obtain ⟨h2, e2⟩ := List.getElem?_eq_some_iff.1 hv
  exact (List.Nodup.getElem_inj_iff nd).1 (e2.trans e1.symm)

theorem tileList_eq : tileList k a X Y Z sh = (List.range 8192).map fun u => (a.from_ k X Y Z u, swz a.turn (sh + u)) := rfl
attribute [irreducible] tileList ins outs

end Lachesis.GemmListener
