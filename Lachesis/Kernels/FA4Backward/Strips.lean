import Kernels.FA4Backward.Layout

/-!
# The bulk reductions, in both directions

A main-kernel CTA has coordinates `(2*p+r,t,b)`, where `p` is a key
pair, `r` the rank and `t` the four-head pack. It issues eight Q strips
per visited tile `m` and two K and V strips per warpgroup `g`. The strip
starts below are byte offsets. The word index `j` is also the index in
`Bulk.update`. K and V cover the padding of the final pair.
-/

namespace Lachesis.Backward.Strips
open Front

set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {c : Call} {y : Cell} {x : Grad} {b t p r m g s j l : Nat}

/-- The Q partial from one key pair. Bits 2–3 of the word pick the
subhead, bits 4–7 the token in this half of the tile. -/
def queryCell (b t m r s j : Nat) : Cell :=
  ⟨.q, b, 4*t+j/4%4, 32*m+16*r+j/16%16,
    64*(j/256%2)+8*s+4*(j/512)+j%4⟩

/-- K and V use the same cell in the two packs of each key head. -/
def keyCell (x : Grad) (b t p r g s j : Nat) : Cell :=
  ⟨x, b, t/2, 256*p+128*r+j/4%128, 64*g+32*s+4*(j/512)+j%4⟩

def queryWord (y : Cell) :=
  4*(4*(y.i%16)+y.h%4) + 256*(y.e/64) + 512*(y.e%8/4) + y.e%4

def keyWord (y : Cell) := 4*(y.i%128) + 512*(y.e%32/4) + y.e%4

def queryStart (c : Call) (b t m r s : Nat) :=
  let a := Buffer.accum .q
  4*(b*c.plane a + t*c.stride a + (16384*m + 8192*r + 1024*s))

def keyStart (c : Call) (x : Grad) (b t p r g s : Nat) :=
  let a := Buffer.accum x
  4*(b*c.plane a + t/2*c.stride a + (32768*p + 16384*r + 8192*g + 4096*s))

/-- The lower end of the query loop. Its upper end is `c.tiles`. -/
theorem query_label (hx : y.x = .q) :
    p ∈ labels c y ↔ p < c.pairs ∧ firstQuery c (256*p)/32 ≤ y.i/32 := by
  simp only [labels, List.mem_range, additions, ite_eq_left hx, Call.pairs, firstQuery]
  omega

theorem key_label (hx : y.x ≠ .q) : l ∈ labels c y ↔ l < 2 := by
  simp only [labels, List.mem_range, additions, ite_eq_right hx]

/-! ## Recover the strip coordinates from an arbitrary word -/

private theorem query_col {d a v : Nat} (hd : d < 2) (hs : s < 8) (ha : a < 2) (hv : v < 4) :
    let e := 64*d+8*s+4*a+v
    e < 128 ∧ e/64 = d ∧ e%64/8 = s ∧ e%8/4 = a ∧ e%4 = v := by
  dsimp only
  omega

private theorem key_col {a v : Nat} (hg : g < 2) (hs : s < 2) (ha : a < 8) (hv : v < 4) :
    let e := 64*g+32*s+4*a+v
    e < 128 ∧ e/64 = g ∧ e%64/32 = s ∧ e%32/4 = a ∧ e%4 = v := by
  dsimp only
  omega

private theorem query_row (m : Nat) {a : Nat} (hr : r < 2) (ha : a < 16) :
    let i := 32*m+16*r+a
    i/32 = m ∧ i%32/16 = r ∧ i%16 = a := by
  dsimp only
  omega

private theorem query_head (t : Nat) {a : Nat} (ha : a < 4) :
    (4*t+a)/4 = t ∧ (4*t+a)%4 = a := by omega

private theorem join_query (j : Nat) :
    4*(4*(j/16%16)+j/4%4) + 256*(j/256%2) + 512*(j/512) + j%4 = j := by
  have h1 := Nat.div_add_mod (j/4) 4
  have h2 := Nat.div_add_mod (j/16) 16
  have h3 := Nat.div_add_mod (j/256) 2
  rw [Nat.div_div_eq_div_mul, show 4*4 = (16 : Nat) by decide] at h1
  rw [Nat.div_div_eq_div_mul, show 16*16 = (256 : Nat) by decide] at h2
  rw [Nat.div_div_eq_div_mul, show 256*2 = (512 : Nat) by decide] at h3
  calc
    _ = 4*(4*(16*(2*(j/512)+j/256%2)+j/16%16)+j/4%4)+j%4 := by ring
    _ = j := by rw [h3,h2,h1,Nat.div_add_mod]

theorem query_coords (b t m : Nat) (hr : r < 2) (hs : s < 8) (hj : j < 1024) :
    let y := queryCell b t m r s j
    y.h/4 = t ∧ y.i/32 = m ∧ y.i%32/16 = r ∧ y.e%64/8 = s ∧ queryWord y = j ∧ y.e < 128 := by
  obtain ⟨he,hd,hstrip,ha,hv⟩ := query_col (Nat.mod_lt (j/256) (by decide : 0 < 2)) hs
    (by omega : j/512 < 2) (Nat.mod_lt j (by decide : 0 < 4))
  obtain ⟨tile,rank,hi⟩ := query_row m hr (Nat.mod_lt (j/16) (by decide : 0 < 16))
  obtain ⟨head,hh⟩ := query_head t (Nat.mod_lt (j/4) (by decide : 0 < 4))
  dsimp only [queryCell, queryWord]
  refine ⟨head, tile, rank, hstrip, ?_, he⟩
  rw [hi, hh, hd, ha, hv]
  exact join_query j

theorem key_coords (x : Grad) (b t p : Nat) (hr : r < 2) (hg : g < 2) (hs : s < 2) (hj : j < 4096) :
    let y := keyCell x b t p r g s j
    y.i/256 = p ∧ y.i%256/128 = r ∧ y.e/64 = g ∧ y.e%64/32 = s ∧ keyWord y = j ∧ y.e < 128 := by
  obtain ⟨he,hgroup,hstrip,ha,hv⟩ := key_col hg hs (by omega : j/512 < 8)
    (Nat.mod_lt j (by decide : 0 < 4))
  have hi : (256*p+128*r+j/4%128)%128 = j/4%128 := by omega
  dsimp only [keyCell, keyWord]
  refine ⟨by omega, by omega, hgroup, hstrip, ?_, he⟩
  rw [hi, ha, hv]
  clear * - j
  omega

/-! ## From one instruction in an active CTA to its label and destination -/

theorem query (hc : c.Sizes) (hb : b < c.batch) (ht : t < c.packs) (hp : p < c.pairs)
    (hr : r < 2) (lo : firstQuery c (256*p)/32 ≤ m) (hm : m < c.tiles)
    (hs : s < 8) (hj : j < 1024) :
    let y := queryCell b t m r s j
    y.Valid c ∧ p ∈ labels c y ∧
      writer c y p = linearIndex (2*c.pairs,c.packs,c.batch) (2*p+r,t,b) ∧
      accumulator c y = c.base (.accum .q) + queryStart c b t m r s + 4*j := by
  intro y
  obtain ⟨head,tile,rank,strip,word,col⟩ := query_coords b t m hr hs hj
  change y.h/4 = t at head
  change y.i/32 = m at tile
  change y.i%32/16 = r at rank
  change y.e%64/8 = s at strip
  change queryWord y = j at word
  have hx : y.x = .q := rfl
  have valid : y.Valid c := by
    refine ⟨hb, ?_, ?_, col⟩
    · change y.h < 8*c.heads
      unfold Call.packs at ht
      omega
    · change y.i < c.queries
      unfold Call.tiles at hm
      omega
  refine ⟨valid, (query_label hx).mpr ⟨hp,by rwa [tile]⟩, ?_, ?_⟩
  · simp only [writer, ite_eq_left hx, linearIndex, head, rank]; rfl
  · obtain ⟨_,_,_,_,_,_,addr⟩ := Layout.query_strip hc valid hx
    unfold queryWord at word
    rw [head,tile,rank,strip,word] at addr
    exact addr

theorem key (hc : c.Sizes) (hx : x ≠ .q) (hb : b < c.batch) (ht : t < c.packs)
    (hp : p < c.pairs) (hr : r < 2) (hg : g < 2) (hs : s < 2) (hj : j < 4096) :
    let y := keyCell x b t p r g s j
    y.Valid { c with keys := c.padded .k } ∧ t%2 ∈ labels c y ∧
      writer c y (t%2) = linearIndex (2*c.pairs,c.packs,c.batch) (2*p+r,t,b) ∧
      accumulator c y = c.base (.accum x) + keyStart c x b t p r g s + 4*j := by
  intro y
  obtain ⟨pair,rank,group,strip,word,col⟩ := key_coords x b t p hr hg hs hj
  change y.i/256 = p at pair
  change y.i%256/128 = r at rank
  change y.e/64 = g at group
  change y.e%64/32 = s at strip
  change keyWord y = j at word
  have hq : y.x ≠ .q := hx
  have valid : y.Valid { c with keys := c.padded .k } := by
    refine ⟨hb, ?_, ?_, col⟩
    · have head : t/2 < c.heads := by unfold Call.packs at ht; omega
      cases h : y.x with
      | q => exact (hq h).elim
      | k | v => exact head
    · have row : y.i < 256*c.pairs := by omega
      cases h : y.x with
      | q => exact (hq h).elim
      | k | v => exact row
  refine ⟨valid, (key_label hq).mpr (Nat.mod_lt t (by decide)), ?_, ?_⟩
  · have hrow : y.i/128 = 2*p+r := by omega
    have hpack : 2*y.h+t%2 = t := Nat.div_add_mod t 2
    simp only [writer, ite_eq_right hq, linearIndex, hrow, hpack]; rfl
  · obtain ⟨_,_,_,_,_,_,_,addr⟩ := Layout.key_strip hc valid hq
    unfold keyWord at word
    rw [pair,rank,group,strip,word] at addr
    exact addr

/-! ## From any label to the strip and word that contribute it -/

private theorem same_cell {z : Cell} (hc : c.Sizes)
    (hy : y.Valid { c with keys := c.padded .k }) (hz : z.Valid { c with keys := c.padded .k })
    (hx : y.x = z.x) (addr : accumulator c y = accumulator c z) : y = z := by
  apply Layout.accumulator_unique hc hy hz hx
  rw [addr]
  unfold Apart
  omega

theorem of_query (hc : c.Sizes) (hy : y.Valid c) (hx : y.x = .q) (hp : p ∈ labels c y) :
    let t := y.h/4
    let m := y.i/32
    let r := y.i%32/16
    let s := y.e%64/8
    let j := queryWord y
    y.b < c.batch ∧ t < c.packs ∧ p < c.pairs ∧ r < 2 ∧
      firstQuery c (256*p)/32 ≤ m ∧ m < c.tiles ∧ s < 8 ∧ j < 1024 ∧
      queryCell y.b t m r s j = y ∧
      writer c y p = linearIndex (2*c.pairs,c.packs,c.batch) (2*p+r,t,y.b) ∧
      accumulator c y = c.base (.accum .q) + queryStart c y.b t m r s + 4*j := by
  intro t m r s j
  have ht : t < c.packs := by
    have h := hy.2.1
    rw [hx] at h
    change y.h < 8*c.heads at h
    dsimp only [t, Call.packs]
    omega
  obtain ⟨pair,lo⟩ := (query_label hx).mp hp
  obtain ⟨hm,hr,hs,hj,_,_,addr⟩ := Layout.query_strip hc hy hx
  obtain ⟨valid,_,owner,w⟩ := query (j := j) hc hy.1 ht pair hr lo hm hs hj
  have cell : queryCell y.b t m r s j = y :=
    same_cell hc (Layout.stored valid) (Layout.stored hy) hx.symm (w.trans addr.symm)
  exact ⟨hy.1, ht, pair, hr, lo, hm, hs, hj, cell,
    (congrArg (fun z => writer c z p) cell).symm.trans owner, addr⟩

/-- Both ranks run even when one rank contains only padding. -/
theorem has_work (hc : c.Sizes) (hp : p < c.pairs) :
    firstQuery c (256*p)/32 < c.tiles := by
  have h := (Layout.schedule hc hp).2.1
  have hf := hc.full
  unfold Call.tiles
  omega

/-- Includes every real output cell by `Layout.stored`. -/
theorem of_key (hc : c.Sizes) (hy : y.Valid { c with keys := c.padded .k })
    (hx : y.x ≠ .q) (hl : l ∈ labels c y) :
    let t := 2*y.h+l
    let p := y.i/256
    let r := y.i%256/128
    let g := y.e/64
    let s := y.e%64/32
    let j := keyWord y
    y.b < c.batch ∧ t < c.packs ∧ p < c.pairs ∧ r < 2 ∧
      firstQuery c (256*p)/32 < c.tiles ∧ g < 2 ∧ s < 2 ∧ j < 4096 ∧
      t%2 = l ∧ keyCell y.x y.b t p r g s j = y ∧
      writer c y l = linearIndex (2*c.pairs,c.packs,c.batch) (2*p+r,t,y.b) ∧
      accumulator c y = c.base (.accum y.x) + keyStart c y.x y.b t p r g s + 4*j := by
  intro t p r g s j
  have small := (key_label hx).mp hl
  have ht : t < c.packs := by
    have hh : y.h < c.heads := by
      have h := hy.2.1
      cases hq : y.x with
      | q => exact (hx hq).elim
      | k | v => rw [hq] at h; exact h
    dsimp only [t, Call.packs]
    omega
  have head : t/2 = y.h := by dsimp only [t]; omega
  have label : t%2 = l := by dsimp only [t]; omega
  obtain ⟨hp,hr,hg,hs,hj,_,_,addr⟩ := Layout.key_strip hc hy hx
  obtain ⟨valid,_,owner,w⟩ := key (j := j) hc hx hy.1 ht hp hr hg hs hj
  have address : accumulator c y = c.base (.accum y.x) + keyStart c y.x y.b t p r g s + 4*j := by
    dsimp only [keyStart]
    rw [head]
    exact addr
  have cell : keyCell y.x y.b t p r g s j = y := same_cell hc valid hy rfl (w.trans address.symm)
  rw [label] at owner
  exact ⟨hy.1, ht, hp, hr, has_work hc hp, hg, hs, hj, label, cell,
    (congrArg (fun z => writer c z l) cell).symm.trans owner, address⟩

end Lachesis.Backward.Strips

#print axioms Lachesis.Backward.Strips.of_query
#print axioms Lachesis.Backward.Strips.of_key
