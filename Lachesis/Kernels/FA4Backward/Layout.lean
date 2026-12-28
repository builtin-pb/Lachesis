import Kernels.FA4Backward.Accounting
import Proofs.Kit.Real

/-!
# Global addresses in the backward pass

The visible matrices use two bytes per cell. Statistics and accumulator
words use four. The latter are addressed in packed rows for Q and include
the entire final pair for K and V. The launch strides are wide, whereas
tile arithmetic within a scratch head must fit a signed 32-bit word.
-/

namespace Lachesis.Backward.Layout
open Front

set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {c : Call} {y z : Cell} {x : Buffer} {b h i b' h' i' : Nat}

private theorem pack_lt {b n j k : Nat} (hb : b < n) (hj : j < k) : b*k+j < n*k :=
  Lachesis.Real.mix_lt (y' := 0) hj (.inl hb)

private theorem cells (hx : y.x = z.x) (hb : y.b = z.b) (hh : y.h = z.h)
    (hi : y.i = z.i) (he : y.e = z.e) : y = z := by
  cases y; cases z; simp_all

/-! ## Strides and widths -/

theorem widths (hc : c.Sizes) :
    c.queries < 2^22 ∧ c.keys ≤ c.padded .k ∧ c.padded .k < 2^24 ∧
    c.tiles < 2^17 ∧ 2*c.pairs < 2^17 ∧ (c.keys+127)/128 ≤ 2*c.pairs ∧
    4*c.queries+127 < 2^31 := by
  have hw := hc.words
  simp only [Call.padded, Call.tiles, Call.pairs] at hw ⊢
  omega

theorem stride_lt (hc : c.Sizes) (d : Grad) : c.stride (.accum d) < 2^31 := by
  cases d with
  | q => exact hc.words.1
  | k | v => exact hc.words.2

theorem batch_bytes (hc : c.Sizes) (x : Buffer) : c.bytes x ≤ c.batch * 2^42 := by
  have hq : 256*c.queries*c.channels .q < 2^40 := by
    rw [show 256*c.queries*c.channels .q = 2048*c.heads*c.queries by unfold Call.channels; ring]
    exact hc.maps.1
  have hk : 256*c.keys*c.heads < 2^40 := by
    rw [show 256*c.keys*c.heads = 256*c.heads*c.keys by ring]
    exact hc.maps.2
  have hstat : 4*c.plane .dot = 4*c.queries*c.channels .q := by
    simp only [Call.plane, Call.packs, Call.padded, Call.channels]; ring
  have hq' : 4*c.plane (.accum .q) = 2*(256*c.queries*c.channels .q) := by
    simp only [Call.plane, Call.stride, Call.groups, Call.packs, Call.padded, Call.channels]; ring
  have hk' : 4*c.plane (.accum .k) ≤ 2^42 := by
    have pad : c.padded .k ≤ c.keys + 255 := by simp only [Call.padded, Call.pairs]; omega
    have tail := Nat.mul_le_mul_left (256*c.heads) pad
    rw [Nat.mul_add] at tail
    have bound := hc.maps.2
    have grid := hc.grid.2
    unfold Call.packs at grid
    rw [show 4*c.plane (.accum .k) = 2*(256*c.heads*c.padded .k) by
      simp only [Call.plane, Call.stride, Call.groups]; ring]
    omega
  have h40 : (2:Nat)^40 ≤ 2^42 := by decide
  unfold Call.bytes
  apply Nat.mul_le_mul_left c.batch
  cases x with
  | q | o | g => exact hq.le.trans h40
  | k | v => exact hk.le.trans h40
  | result d =>
    cases d with
    | q => exact hq.le.trans h40
    | k | v => exact hk.le.trans h40
  | lse => change 4*c.queries*c.channels .q ≤ 2^42; rw [Nat.mul_assoc] at hq ⊢; omega
  | dot | log₂ =>
    change 4*c.plane .dot ≤ 2^42
    rw [hstat]
    rw [Nat.mul_assoc] at hq ⊢
    omega
  | accum d =>
    cases d with
    | q => change 4*c.plane (.accum .q) ≤ 2^42; omega
    | k | v => exact hk'

theorem bytes_lt (hc : c.Sizes) (x : Buffer) : c.bytes x < 2^58 := by
  have hb : c.batch < 2^16 := by have := hc.grid.1; omega
  exact (batch_bytes hc x).trans_lt (Nat.mul_lt_mul_of_pos_right hb (by decide : 0 < 2^42))

theorem end_lt {a : KLaunch} {d : KDecoded} (ha : a.Admits d) (hm : c.Memory a) (x : Buffer) :
    c.base x + c.bytes x < 2^64 := by
  obtain ⟨A, hA, -, hhi⟩ := (hm.allocated x).2.2
  exact hhi.trans_lt (ha.below _ hA)

theorem schedule (hc : c.Sizes) {p : Nat} (hp : p < c.pairs) :
    let diff := 4 * ((c.queries : ℤ) + 256*p - c.keys)
    256*p < c.keys ∧ firstQuery c (256*p) < c.queries ∧
      -(2^26 : ℤ) < diff ∧ diff < 2^26 := by
  have h := widths hc
  have hpos := hc.positive.2.2.1
  unfold Call.pairs at hp
  dsimp only [firstQuery]
  omega

theorem query_tile (hc : c.Sizes) {m r s j : Nat} (hm : m < c.tiles)
    (hr : r < 2) (hs : s < 8) (hj : j < 1024) :
    let w := 16384*m + 8192*r + 1024*s + j
    w < c.stride (.accum .q) ∧ w < 2^31 := by
  intro w
  have h : w < c.stride (.accum .q) := by
    simp only [w, Call.stride, Call.padded, Call.tiles] at hm ⊢
    omega
  exact ⟨h, h.trans (stride_lt hc _)⟩

theorem key_tile (hc : c.Sizes) {p r g s j : Nat} (hp : p < c.pairs)
    (hr : r < 2) (hg : g < 2) (hs : s < 2) (hj : j < 4096) :
    let w := 32768*p + 16384*r + 8192*g + 4096*s + j
    w < c.stride (.accum .k) ∧ w < 2^31 := by
  intro w
  have h : w < c.stride (.accum .k) := by
    simp only [w, Call.stride, Call.padded]
    omega
  exact ⟨h, h.trans (stride_lt hc _)⟩

/-! ## Visible matrices -/

/-- Both the individual BF16 cell and the pair read by `input` are
inside the buffer, including at the odd last column. -/
theorem matrix (hy : y.Valid c)
    (hx : x = .result y.x ∨ (y.x = .q ∧ x ∈ [Buffer.q,.o,.g]) ∨
      (y.x ≠ .q ∧ x ∈ [Buffer.k,.v])) :
    let addr := c.matrix x y.b y.h y.i
    c.base x ≤ addr y.e ∧ addr y.e + 2 ≤ c.base x + c.bytes x ∧
      c.base x ≤ addr (y.e/2*2) ∧ addr (y.e/2*2) + 4 ≤ c.base x + c.bytes x := by
  have shape : c.bytes x = c.batch * (256*c.rows y.x*c.channels y.x) ∧
      ∀ e, c.matrix x y.b y.h y.i e =
        c.base x + 2*(((y.b*c.rows y.x+y.i)*c.channels y.x+y.h)*128+e) := by
    rcases hx with rfl | ⟨hq,hx⟩ | ⟨hk,hx⟩
    · exact ⟨rfl, fun _ => rfl⟩
    · rw [hq]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl <;> exact ⟨rfl, fun _ => rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      cases h : y.x with
      | q => exact (hk h).elim
      | k | v => rcases hx with rfl|rfl <;> exact ⟨rfl, fun _ => rfl⟩
  obtain ⟨hb, hh, hi, he⟩ := hy
  have lim := pack_lt (pack_lt hb hi) hh
  simp only [shape.1, shape.2]
  rw [show c.batch*(256*c.rows y.x*c.channels y.x) = 256*(c.batch*c.rows y.x*c.channels y.x) by ring]
  omega

private theorem half_overlap {base l r : Nat}
    (ho : ¬Apart (base + 2*l) 2 (base + 2*r) 2) : l = r := by
  unfold Apart at ho
  omega

set_option maxRecDepth 16384 in
theorem result_disjoint (hy : y.Valid c) (hz : z.Valid c) (hx : y.x = z.x) (hne : y ≠ z) :
    Apart (c.matrix (.result y.x) y.b y.h y.i y.e) 2
      (c.matrix (.result z.x) z.b z.h z.i z.e) 2 := by
  obtain ⟨-, hh, hi, he⟩ := hy
  obtain ⟨-, hh', hi', he'⟩ := hz
  rw [hx] at hh hi
  by_contra overlap
  change ¬Apart (c.base (.result y.x) + 2*(((y.b*c.rows y.x+y.i)*c.channels y.x+y.h)*128+y.e)) 2
    (c.base (.result z.x) + 2*(((z.b*c.rows z.x+z.i)*c.channels z.x+z.h)*128+z.e)) 2 at overlap
  rw [hx] at overlap
  obtain ⟨eq, col⟩ := Lachesis.Real.digit he he' (half_overlap overlap)
  obtain ⟨row, head⟩ := Lachesis.Real.digit hh hh' eq
  obtain ⟨batch, token⟩ := Lachesis.Real.digit hi hi' row
  exact hne (cells hx batch head token col)

theorem lse (hb : b < c.batch) (hh : h < c.channels .q) (hi : i < c.queries) :
    let addr := c.base .lse + 4*((b*c.channels .q+h)*c.queries+i)
    c.base .lse ≤ addr ∧ addr+4 ≤ c.base .lse+c.bytes .lse := by
  have bound := pack_lt (pack_lt hb hh) hi
  simp only [Call.bytes]
  rw [show c.batch*(4*c.queries*c.channels .q) = 4*(c.batch*c.channels .q*c.queries) by ring]
  omega

/-! ## Packed statistics and the three accumulators -/

private theorem inside {B P S p w addr base : Nat}
    (hb : b < B) (hp : p < P) (hw : w < S)
    (ha : addr = base + 4*(b*(P*S)+p*S+w)) :
    base ≤ addr ∧ addr+4 ≤ base + B*(4*(P*S)) := by
  have bound := pack_lt hb (pack_lt hp hw)
  rw [show B*(4*(P*S)) = 4*(B*(P*S)) by ring]
  omega

private theorem overlap {P S p w p' w' base : Nat} (hp : p < P) (hp' : p' < P)
    (hw : w < S) (hw' : w' < S)
    (ho : ¬Apart (base + 4*(b*(P*S)+p*S+w)) 4 (base + 4*(b'*(P*S)+p'*S+w')) 4) :
    b = b' ∧ p = p' ∧ w = w' := by
  have eq : b*(P*S)+(p*S+w) = b'*(P*S)+(p'*S+w') := by unfold Apart at ho; omega
  obtain ⟨hb, inner⟩ := Lachesis.Real.digit (pack_lt hp hw) (pack_lt hp' hw') eq
  exact ⟨hb, Lachesis.Real.digit hw hw' inner⟩

private theorem packed (hh : h < c.channels .q) (hi : i < c.queries) :
    h/4 < c.packs ∧ 4*i+h%4 < c.padded .q := by
  simp only [Call.channels, Call.packs, Call.padded] at hh ⊢
  omega

theorem statistic_range (hc : c.Sizes) (hx : x = .dot ∨ x = .log₂)
    (hb : b < c.batch) (hh : h < c.channels .q) (hi : i < c.queries) :
    c.base x ≤ statistic c x b h i ∧ statistic c x b h i + 4 ≤ c.base x + c.bytes x ∧
      4*i+h%4 < 2^31 := by
  obtain ⟨hp, hw⟩ := packed hh hi
  have ha : statistic c x b h i = c.base x + 4*(b*(c.packs*c.padded .q)+h/4*c.padded .q+(4*i+h%4)) := by
    rcases hx with rfl|rfl <;> simp only [statistic, Call.plane, Call.stride, Nat.add_assoc]
  obtain ⟨lo, up⟩ := inside hb hp hw ha
  have h31 := hc.words.1
  exact ⟨lo, by rcases hx with rfl|rfl <;> exact up, by omega⟩

theorem statistic_unique (hx : x = .dot ∨ x = .log₂)
    (hh : h < c.channels .q) (hi : i < c.queries)
    (hh' : h' < c.channels .q) (hi' : i' < c.queries)
    (ho : ¬Apart (statistic c x b h i) 4 (statistic c x b' h' i') 4) :
    b = b' ∧ h = h' ∧ i = i' := by
  obtain ⟨hp, hw⟩ := packed hh hi
  obtain ⟨hp', hw'⟩ := packed hh' hi'
  have H : ¬Apart (c.base x + 4*(b*(c.packs*c.padded .q)+h/4*c.padded .q+(4*i+h%4))) 4
      (c.base x + 4*(b'*(c.packs*c.padded .q)+h'/4*c.padded .q+(4*i'+h'%4))) 4 := by
    rcases hx with rfl|rfl <;> simpa only [statistic, Call.plane, Call.stride, Nat.add_assoc] using ho
  obtain ⟨hb, hg, he⟩ := overlap hp hp' hw hw' H
  exact ⟨hb, by omega, by omega⟩

/-- In the storage domain `Cell.Valid` uses the full padded key count.
This leaves the query domain and both head counts unchanged. -/
theorem stored (hy : y.Valid c) : y.Valid { c with keys := c.padded .k } := by
  obtain ⟨hb, hh, hi, he⟩ := hy
  refine ⟨hb, ?_, ?_, he⟩
  · cases hx : y.x <;> rw [hx] at hh <;> exact hh
  · cases hx : y.x <;> rw [hx] at hi
    · exact hi
    all_goals
      change y.i < c.keys at hi
      change y.i < c.padded .k
      simp only [Call.padded, Call.pairs]
      omega

private theorem assemble {base p g s n a v : Nat} (hs : s < 2^31)
    (hp : p < g) (hw : n+a+v < s) :
    p < g ∧ ∃ w < s, w < 2^31 ∧
      base + 4*(b+p*s+n+a+v) = base + 4*(b+p*s+w) :=
  ⟨hp, n+a+v, hw, hw.trans hs, by omega⟩

/-- Separate the wide batch/head products from the signed within-head
index. Only complete 128-row tiles enter the swizzle. -/
theorem accumulator_index (hc : c.Sizes) (hy : y.Valid { c with keys := c.padded .k }) :
    let a := Buffer.accum y.x
    let p := if y.x = .q then y.h/4 else y.h
    p < c.groups y.x ∧ ∃ w < c.stride a, w < 2^31 ∧
      accumulator c y = c.base a + 4*(y.b*c.plane a + p*c.stride a + w) := by
  obtain ⟨-, hh, hi, he⟩ := hy
  have hfull := hc.full
  cases hx : y.x with
  | q =>
    simp only [hx, Call.rows, Call.channels] at hh hi
    simp only [accumulator, hx, ↓reduceIte]
    apply assemble (stride_lt hc .q)
    · simp only [Call.groups, Call.packs]; omega
    · simp only [Call.stride, Call.padded]; omega
  | k | v =>
    simp only [hx, Call.rows, Call.channels] at hh hi
    simp only [accumulator, hx, reduceCtorEq, ↓reduceIte]
    apply assemble (stride_lt hc _) hh
    simp only [Call.stride, Call.padded] at hi ⊢
    omega

theorem accumulator_range (hc : c.Sizes) (hy : y.Valid { c with keys := c.padded .k }) :
    let a := Buffer.accum y.x
    c.base a ≤ accumulator c y ∧ accumulator c y + 4 ≤ c.base a + c.bytes a := by
  obtain ⟨hp, w, hw, -, ha⟩ := accumulator_index hc hy
  exact inside hy.1 hp hw ha

private theorem tail_eq {base high l l' n n' v v' : Nat}
    (h : base + 4*(high+l+n+v) = base + 4*(high+l'+n'+v')) :
    l+n+v = l'+n'+v' := by omega

/-- Read the swizzle as mixed-radix digits, from the low two column bits
up through the packed tile number. -/
private theorem query_digits {r e r' e' : Nat} (he : e < 128) (he' : e' < 128)
    (eq : 16384*(r/128) + (8192*(r%128/64) + 4*(r%128%64) + 256*(e/64) + 512*(e%64/4)) + e%4 =
          16384*(r'/128) + (8192*(r'%128/64) + 4*(r'%128%64) + 256*(e'/64) + 512*(e'%64/4)) + e'%4) :
    r = r' ∧ e = e' := by
  have shape (i j : Nat) :
      16384*(i/128) + (8192*(i%128/64) + 4*(i%128%64) + 256*(j/64) + 512*(j%64/4)) + j%4 =
      (((((i/128)*2+i%128/64)*16+j%64/4)*2+j/64)*64+i%128%64)*4+j%4 := by ring
  have half (i : Nat) : i%128/64 < 2 := by omega
  have strip (j : Nat) : j%64/4 < 16 := by omega
  rw [shape, shape] at eq
  obtain ⟨eq, lo⟩ := Lachesis.Real.digit (Nat.mod_lt e (by decide : 0 < 4))
    (Nat.mod_lt e' (by decide : 0 < 4)) eq
  obtain ⟨eq, row⟩ := Lachesis.Real.digit (Nat.mod_lt (r%128) (by decide : 0 < 64))
    (Nat.mod_lt (r'%128) (by decide : 0 < 64)) eq
  obtain ⟨eq, group⟩ := Lachesis.Real.digit (by clear * - he; omega : e/64 < 2)
    (by clear * - he'; omega : e'/64 < 2) eq
  obtain ⟨eq, mid⟩ := Lachesis.Real.digit (strip e) (strip e') eq
  obtain ⟨tile, rank⟩ := Lachesis.Real.digit (half r) (half r') eq
  constructor
  · clear * - tile rank row; omega
  · clear * - lo mid group; omega

private theorem key_digits {r e r' e' : Nat} (he : e < 128) (he' : e' < 128)
    (eq : 16384*(r/128) + (4*(r%128) + 512*(e/4)) + e%4 =
          16384*(r'/128) + (4*(r'%128) + 512*(e'/4)) + e'%4) :
    r = r' ∧ e = e' := by
  have shape (i j : Nat) :
      16384*(i/128) + (4*(i%128) + 512*(j/4)) + j%4 =
      ((i/128*32+j/4)*128+i%128)*4+j%4 := by ring
  rw [shape, shape] at eq
  obtain ⟨eq, lo⟩ := Lachesis.Real.digit (Nat.mod_lt e (by decide : 0 < 4))
    (Nat.mod_lt e' (by decide : 0 < 4)) eq
  obtain ⟨eq, row⟩ := Lachesis.Real.digit (Nat.mod_lt r (by decide : 0 < 128))
    (Nat.mod_lt r' (by decide : 0 < 128)) eq
  obtain ⟨tile, hi⟩ := Lachesis.Real.digit (by clear * - he; omega : e/4 < 32)
    (by clear * - he'; omega : e'/4 < 32) eq
  omega

/-- Equality even of one byte forces equality of batch, group, row and
column. For Q the row also recovers the low two bits of the head. -/
theorem accumulator_unique (hc : c.Sizes)
    (hy : y.Valid { c with keys := c.padded .k }) (hz : z.Valid { c with keys := c.padded .k })
    (hx : y.x = z.x) (ho : ¬Apart (accumulator c y) 4 (accumulator c z) 4) :
    y = z := by
  obtain ⟨hp, w, hw, -, ha⟩ := accumulator_index hc hy
  obtain ⟨hp', w', hw', -, ha'⟩ := accumulator_index hc hz
  rw [hx] at hp hw
  rw [ha, ha', hx] at ho
  obtain ⟨hb, pack, eq⟩ := overlap hp hp' hw hw' ho
  have same : accumulator c y = accumulator c z := by rw [ha, ha', hx, hb, pack, eq]
  have he := hy.2.2.2
  have he' := hz.2.2.2
  by_cases hq : z.x = .q
  · simp only [hq, ↓reduceIte] at pack
    simp only [accumulator, hx, hq, hb, pack, ↓reduceIte] at same
    obtain ⟨row, col⟩ := query_digits he he' (tail_eq same)
    clear * - hx hb pack row col
    exact cells hx hb (by omega) (by omega) col
  · simp only [hq, ↓reduceIte] at pack
    simp only [accumulator, hx, hq, hb, pack, ↓reduceIte] at same
    obtain ⟨row, col⟩ := key_digits he he' (tail_eq same)
    exact cells hx hb pack row col

theorem accumulator_disjoint (hc : c.Sizes)
    (hy : y.Valid { c with keys := c.padded .k }) (hz : z.Valid { c with keys := c.padded .k })
    (hx : y.x = z.x) (hne : y ≠ z) :
    Apart (accumulator c y) 4 (accumulator c z) 4 := by
  by_contra ho
  exact hne (accumulator_unique hc hy hz hx ho)

/-! ## Destinations of the bulk reductions

`off` is the strip start within a head, in words. `j` is both the
source word and the RMW index in `Bulk.events`. The entire transfer
fits the head, including a final strip with padded K/V rows. -/

theorem query_strip (hc : c.Sizes) (hy : y.Valid c) (hx : y.x = .q) :
    let a := Buffer.accum .q
    let m := y.i/32
    let r := y.i%32/16
    let s := y.e%64/8
    let j := 4*(4*(y.i%16)+y.h%4) + 256*(y.e/64) + 512*(y.e%8/4) + y.e%4
    let off := 16384*m + 8192*r + 1024*s
    m < c.tiles ∧ r < 2 ∧ s < 8 ∧ j < 1024 ∧
      off+1024 ≤ c.stride a ∧ off+1024 ≤ 2^31 ∧
      accumulator c y = c.base a + 4*(y.b*c.plane a + y.h/4*c.stride a + off) + 4*j := by
  intro a m r s j off
  have he := hy.2.2.2
  have hm : m < c.tiles := by
    have hf := hc.full
    have hi := hy.2.2.1
    rw [hx] at hi
    change y.i < c.queries at hi
    dsimp only [m, Call.tiles]
    omega
  have hr : r < 2 := by dsimp only [r]; omega
  have hs : s < 8 := by dsimp only [s]; omega
  have hj : j < 1024 := by dsimp only [j]; omega
  have last := query_tile hc hm hr hs (by decide : 1023 < 1024)
  refine ⟨hm, hr, hs, hj, last.1, last.2, ?_⟩
  have tile : (4*y.i+y.h%4)/128 = y.i/32 := by omega
  have rank : (4*y.i+y.h%4)%128/64 = y.i%32/16 := by omega
  have row : (4*y.i+y.h%4)%128%64 = 4*(y.i%16)+y.h%4 := by omega
  simp only [accumulator, hx, ↓reduceIte, a, off, m, r, s, j, tile, rank, row]
  omega

theorem key_strip (hc : c.Sizes) (hy : y.Valid { c with keys := c.padded .k }) (hx : y.x ≠ .q) :
    let a := Buffer.accum y.x
    let p := y.i/256
    let r := y.i%256/128
    let g := y.e/64
    let s := y.e%64/32
    let j := 4*(y.i%128) + 512*(y.e%32/4) + y.e%4
    let off := 32768*p + 16384*r + 8192*g + 4096*s
    p < c.pairs ∧ r < 2 ∧ g < 2 ∧ s < 2 ∧ j < 4096 ∧
      off+4096 ≤ c.stride a ∧ off+4096 ≤ 2^31 ∧
      accumulator c y = c.base a + 4*(y.b*c.plane a + y.h*c.stride a + off) + 4*j := by
  intro a p r g s j off
  have he := hy.2.2.2
  have hp : p < c.pairs := by
    have hi := hy.2.2.1
    have hrow : y.i < 256*c.pairs := by
      cases hx' : y.x with
      | q => exact (hx hx').elim
      | k | v => rw [hx'] at hi; exact hi
    dsimp only [p]
    omega
  have hr : r < 2 := by dsimp only [r]; omega
  have hg : g < 2 := by dsimp only [g]; omega
  have hs : s < 2 := by dsimp only [s]; omega
  have hj : j < 4096 := by dsimp only [j]; omega
  have last := key_tile hc hp hr hg hs (by decide : 4095 < 4096)
  have stride : c.stride a = c.stride (.accum .k) := by
    unfold a
    cases hx' : y.x with
    | q => exact (hx hx').elim
    | k | v => rfl
  refine ⟨hp, hr, hg, hs, hj, by rw [stride]; exact last.1, last.2, ?_⟩
  simp only [accumulator, hx, ↓reduceIte, a, off, p, r, g, s, j]
  omega

end Lachesis.Backward.Layout

#print axioms Lachesis.Backward.Layout.accumulator_disjoint
#print axioms Lachesis.Backward.Layout.result_disjoint
