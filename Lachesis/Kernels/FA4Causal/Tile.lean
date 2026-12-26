import Kernels.FA4Causal.Walk

/-! # The numbers of a tile, as the text reckons them

Each lemma takes the equations of the lines of a stretch, between any numbers, as `Go.seg` hands them back, and says what comes out in the terms of `Trace.lean`. A signed word that may be negative is `wd z`, the word of the number `z`; `wd_*` reckon with such words, and a number written in the text is one by `rfl` (`show (4294967295 : Nat) = wd (-1) from rfl`).
-/

namespace Lachesis.FA4Causal
open Front Flow

/-! ## Signed words -/

/-- The 32-bit word of a signed number. -/
def wd (z : Int) : Nat := ofInt 32 z
/-- A number that a signed word holds. -/
abbrev Fits32 (z : Int) : Prop := -2 ^ 31 ≤ z ∧ z < 2 ^ 31

section
variable {a b : Int} {n p : Nat}
theorem wd_nat (h : n < 2 ^ 32) : wd n = n := ofInt_nat h
theorem wd_lt32 (a : Int) : wd a < 2 ^ 32 := by unfold wd ofInt; omega
theorem toInt_wd (h : Fits32 a) : toInt 32 (wd a) = a := by unfold toInt wd ofInt; obtain ⟨h1, h2⟩ := h; split <;> omega
theorem wd_add (a b : Int) : AluOp.apply (.add 32) [wd a, wd b] = wd (a + b) := by rw [a_add]; unfold wd ofInt; omega
theorem wd_sub (a b : Int) : AluOp.apply (.sub 32) [wd a, wd b] = wd (a - b) := by rw [a_sub]; unfold wd ofInt; omega
theorem wd_dec (a : Int) : AluOp.apply (.add 32) [wd a, 4294967295] = wd (a - 1) := by rw [show (4294967295 : Nat) = wd (-1) from rfl, wd_add]; rfl
theorem wd_dec2 (a : Int) : AluOp.apply (.add 32) [wd a, 4294967294] = wd (a - 2) := by rw [show (4294967294 : Nat) = wd (-2) from rfl, wd_add]; rfl
theorem wd_neg (a : Int) : AluOp.apply (.neg 32) [wd a] = wd (-a) := by change ofInt 32 (-((wd a : Nat) : Int)) = _; unfold wd ofInt; omega
theorem wd_shl (a : Int) (hp : p < 32) : AluOp.apply (.shl 32) [wd a, p] = wd (a * 2 ^ p) := by
  rw [a_shl (P := 2 ^ p) (by rw [Nat.mod_eq_of_lt (by omega)]; exact congrArg _ (Nat.min_eq_left hp.le))]
  apply Int.ofNat_inj.1
  have e (z : Int) : ((wd z : Nat) : Int) = z % 2 ^ 32 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  rw [e]; push_cast; rw [e]; exact (Int.mod_modEq a (2 ^ 32)).mul_right _
theorem wd_sar (h : Fits32 a) (hp : p < 32) : AluOp.apply (.shr 32 true) [wd a, p] = wd (a / 2 ^ p) := by
  change ofInt 32 (toInt 32 (wd a) / 2 ^ Nat.min (p % 2 ^ 32) 32) = _
  rw [toInt_wd h, Nat.mod_eq_of_lt (by omega), show Nat.min p 32 = p from Nat.min_eq_left hp.le]; rfl
theorem wd_min (ha : Fits32 a) (hb : Fits32 b) : AluOp.apply (.min 32 true) [wd a, wd b] = wd (min a b) := by
  change (if decide (toInt 32 (wd b) < toInt 32 (wd a)) = true then wd b % 2 ^ 32 else wd a % 2 ^ 32) = _
  rw [toInt_wd ha, toInt_wd hb, Nat.mod_eq_of_lt (wd_lt32 a), Nat.mod_eq_of_lt (wd_lt32 b)]
  simp only [decide_eq_true_eq]; split <;> congr 1 <;> omega
theorem wd_max (ha : Fits32 a) (hb : Fits32 b) : AluOp.apply (.max 32 true) [wd a, wd b] = wd (max a b) := by
  change (if decide (toInt 32 (wd b) > toInt 32 (wd a)) = true then wd b % 2 ^ 32 else wd a % 2 ^ 32) = _
  rw [toInt_wd ha, toInt_wd hb, Nat.mod_eq_of_lt (wd_lt32 a), Nat.mod_eq_of_lt (wd_lt32 b)]
  simp only [decide_eq_true_eq]; split <;> congr 1 <;> omega
theorem wd_lt (ha : Fits32 a) (hb : Fits32 b) : AluOp.apply (.setp .lt 32 true) [wd a, wd b] = ind (a < b) := by rw [a_lts, toInt_wd ha, toInt_wd hb]
theorem wd_gt (ha : Fits32 a) (hb : Fits32 b) : AluOp.apply (.setp .gt 32 true) [wd a, wd b] = ind (b < a) := by rw [a_gts, toInt_wd ha, toInt_wd hb]
theorem wd_le (ha : Fits32 a) (hb : Fits32 b) : AluOp.apply (.setp .le 32 true) [wd a, wd b] = ind (a ≤ b) := by
  have : AluOp.apply (.setp .le 32 true) [wd a, wd b] = ind (toInt 32 (wd a) ≤ toInt 32 (wd b)) := by simp [AluOp.apply, Cmp.on, Cmp.test, ind]
  rw [this, toInt_wd ha, toInt_wd hb]
theorem wd_ne (ha : Fits32 a) (hb : Fits32 b) : AluOp.apply (.setp .ne 32 false) [wd a, wd b] = ind (a ≠ b) := by
  have e : wd a % 2 ^ 32 = wd b % 2 ^ 32 ↔ a = b := ⟨fun e => by rw [Nat.mod_eq_of_lt (wd_lt32 a), Nat.mod_eq_of_lt (wd_lt32 b)] at e; rw [← toInt_wd ha, ← toInt_wd hb, e], fun e => by rw [e]⟩
  rw [a_ne]; simp only [e, ne_eq]

/-! The same on a line's equation as `Go.seg` gives it (`rw` does not see through `eqs`; these do). A number of the text is `wd` of itself by `rfl`: `lt_wd hr rfl .. (b := 2)`. -/
variable {r r' o : Nat}
theorem dec_wd (hr : r = wd a) (e : o = AluOp.apply (.add 32) [r, 4294967295]) : o = wd (a - 1) := by rw [e, hr, wd_dec]
theorem dec2_wd (hr : r = wd a) (e : o = AluOp.apply (.add 32) [r, 4294967294]) : o = wd (a - 2) := by rw [e, hr, wd_dec2]
theorem add_wd (hr : r = wd a) (hr' : r' = wd b) (e : o = AluOp.apply (.add 32) [r, r']) : o = wd (a + b) := by rw [e, hr, hr', wd_add]
theorem sub_wd (hr : r = wd a) (hr' : r' = wd b) (e : o = AluOp.apply (.sub 32) [r, r']) : o = wd (a - b) := by rw [e, hr, hr', wd_sub]
theorem neg_wd (hr : r = wd a) (e : o = AluOp.apply (.neg 32) [r]) : o = wd (-a) := by rw [e, hr, wd_neg]
theorem min_wd (hr : r = wd a) (hr' : r' = wd b) (ha : Fits32 a) (hb : Fits32 b) (e : o = AluOp.apply (.min 32 true) [r, r']) : o = wd (min a b) := by rw [e, hr, hr', wd_min ha hb]
theorem lt_wd (hr : r = wd a) (hr' : r' = wd b) (ha : Fits32 a) (hb : Fits32 b) (e : o = AluOp.apply (.setp .lt 32 true) [r, r']) : o = ind (a < b) := by rw [e, hr, hr', wd_lt ha hb]
theorem ne_wd (hr : r = wd a) (hr' : r' = wd b) (ha : Fits32 a) (hb : Fits32 b) (e : o = AluOp.apply (.setp .ne 32 false) [r, r']) : o = ind (a ≠ b) := by rw [e, hr, hr', wd_ne ha hb]
end

/-! ## Addresses in shared memory -/

/-- An address by a sum, and by an operand `[r + n]`. -/
theorem adr_add32 {o n : Nat} (h : o + n < 2 ^ 31) : AluOp.apply (.add 32) [adr o, n] = adr (o + n) := by
  rw [a_add, adr_add, adr_eq]; omega
theorem opd_adr {b : Regs} {r o n o' : Nat} (hr : b.lookup r = some (adr o)) (e : o' = o + n) (h : o + n < 2 ^ 31) : opd 0 b (.disp r 32 n) = some (adr o') := by
  subst e
  have := ofInt_add (w := 32) (a := adr o) (b := adr (o + n)) (j := n) (by rw [adr_eq, adr_eq]; push_cast; ring) (by rw [adr_eq]; omega)
  simpa [opd, hr] using this

/-! ## The parameters that the parts load -/

section
variable {k : KLaunch} {d : KDecoded} {q : Call} {c L : Nat}
theorem nblocks_eq : q.nblocks = q.blocks * q.pairs := by unfold Call.nblocks Call.pairs; ring
theorem pairs_small (h : Setup k d q) : q.pairs < 2 ^ 31 := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ h.blocks_pos) h.host.words.2.2.1
theorem blocks_small (h : Setup k d q) : q.blocks < 2 ^ 32 := by have := h.host.words; unfold Call.blocks; omega
theorem heads_small (h : Setup k d q) : q.heads < 2 ^ 32 := by have := pairs_small h; have : q.heads ≤ q.pairs := Nat.le_mul_of_pos_left _ h.host.sizes.1; omega
theorem group_small (h : Setup k d q) : q.group < 2 ^ 32 := by have := h.host.words.2.2.2; have : q.group ≤ q.group * q.blocks := Nat.le_mul_of_pos_right _ h.blocks_pos; omega
theorem arg_blocks (h : Setup k d q) : (k.arg 14).field 0 4 = q.blocks := by have := h.host.schedule; have := h.host.words; have := h.host.dividers.1; rw [h.host.schedule.1, Nat.field, pow_zero, Nat.div_one]; exact Nat.mod_eq_of_lt (blocks_small h)
theorem arg_heads (h : Setup k d q) : (k.arg 15).field 0 4 = q.heads := by have := h.host.schedule; have := h.host.words; have := h.host.dividers.1; rw [h.host.schedule.2.1, Nat.field, pow_zero, Nat.div_one]; exact Nat.mod_eq_of_lt (heads_small h)
theorem arg_group (h : Setup k d q) : (k.arg 17).field 0 4 = q.group := by have := h.host.schedule; have := h.host.words; have := h.host.dividers.1; rw [h.host.schedule.2.2.1, Nat.field, pow_zero, Nat.div_one]; exact Nat.mod_eq_of_lt (group_small h)
theorem arg_full (h : Setup k d q) : (k.arg 26).field 0 4 = q.pairs / q.group := by have := h.host.schedule; have := h.host.words; have := h.host.dividers.1; rw [h.host.schedule.2.2.2, Nat.field, pow_zero, Nat.div_one]; exact Nat.mod_eq_of_lt (lt_trans (lt_of_le_of_lt (Nat.div_le_self _ _) (pairs_small h)) (by decide))

/-! ## Bounds, and one tile to a number -/

theorem nblocks_lt (h : Setup k d q) : q.nblocks < 2 ^ 31 := by
  rw [nblocks_eq]; exact h.host.words.2.2.1
/-- Of the numbers behind a tile: which they give back, and their bounds. -/
theorem tile_parts (h : Setup k d q) (hL : L < q.nblocks) : q.gid L * (q.group * q.blocks) + q.grem L = L ∧ q.tileX L < q.blocks ∧ q.pair_ L < q.batches * q.heads ∧ q.pair_ L / q.group = q.gid L ∧ 0 < q.gsize L := by
  have hg := h.host.dividers.1
  have hb := h.blocks_pos
  have hB : 0 < q.group * q.blocks := Nat.mul_pos hg hb
  have e1 : q.gid L * (q.group * q.blocks) + q.grem L = L := by rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
  have e2 : q.grem L < q.group * q.blocks := Nat.mod_lt _ hB
  have e3 : 0 < q.gsize L := by unfold Call.gsize; split <;> omega
  rw [nblocks_eq] at hL
  have dm := Nat.div_add_mod q.pairs q.group
  have ml := Nat.mod_lt q.pairs hg
  have key : q.gsize L ≤ q.group ∧ q.grem L < q.gsize L * q.blocks ∧ q.gid L * q.group + q.gsize L ≤ q.pairs := by
    unfold Call.gsize
    split
    · rename_i hs
      refine ⟨le_rfl, e2, ?_⟩
      have := Nat.mul_le_mul_right q.group (Nat.succ_le_of_lt hs)
      rw [Nat.succ_mul] at this
      rw [Nat.mul_comm] at dm; omega
    · rename_i hs
      have hs : q.pairs / q.group ≤ q.gid L := Nat.le_of_not_lt hs
      have l1 : q.gid L * (q.group * q.blocks) < q.pairs * q.blocks := by rw [Nat.mul_comm q.pairs]; omega
      have l2 : q.gid L * q.group < q.pairs := by rw [← Nat.mul_assoc] at l1; exact Nat.lt_of_mul_lt_mul_right l1
      have l3 : q.gid L ≤ q.pairs / q.group := (Nat.le_div_iff_mul_le hg).2 l2.le
      have l4 : q.gid L = q.pairs / q.group := le_antisymm l3 hs
      rw [Nat.mul_comm, ← l4] at dm
      have l5 : 0 < q.pairs % q.group := by omega
      rw [show max (q.pairs % q.group) 1 = q.pairs % q.group by omega]
      refine ⟨ml.le, ?_, by omega⟩
      have : L < (q.gid L * q.group + q.pairs % q.group) * q.blocks := by rw [dm, Nat.mul_comm]; exact hL
      rw [Nat.add_mul, Nat.mul_assoc] at this
      omega
  have e4 : q.grem L % q.gsize L < q.gsize L := Nat.mod_lt _ e3
  refine ⟨e1, Nat.div_lt_of_lt_mul key.2.1, ?_, ?_, e3⟩
  · have := key.2.2; change _ < q.pairs; unfold Call.pair_; omega
  · unfold Call.pair_
    rw [Nat.mul_comm, Nat.mul_add_div hg, Nat.div_eq_of_lt (by omega), Nat.add_zero]
theorem tileX_lt (h : Setup k d q) (hL : L < q.nblocks) : q.tileX L < q.blocks := (tile_parts h hL).2.1
theorem tileH_lt (h : Setup k d q) : q.tileH L < q.heads := Nat.mod_lt _ h.host.sizes.2.1
theorem tileB_lt (h : Setup k d q) (hL : L < q.nblocks) : q.tileB L < q.batches := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact (tile_parts h hL).2.2.1)
theorem tile_inj (h : Setup k d q) {L' : Nat} (hL : L < q.nblocks) (hL' : L' < q.nblocks) (hx : q.tileX L = q.tileX L') (hh : q.tileH L = q.tileH L') (hb : q.tileB L = q.tileB L') : L = L' := by
  have hp : q.pair_ L = q.pair_ L' := by rw [← Nat.div_add_mod (q.pair_ L) q.heads, ← Nat.div_add_mod (q.pair_ L') q.heads]; exact congrArg₂ (fun a b => q.heads * a + b) hb hh
  obtain ⟨h1, -, -, h4, h5⟩ := tile_parts h hL
  obtain ⟨h1', -, -, h4', h5'⟩ := tile_parts h hL'
  have hg : q.gid L = q.gid L' := by rw [← h4, ← h4', hp]
  have hm : q.grem L % q.gsize L = q.grem L' % q.gsize L' := by unfold Call.pair_ at hp; rw [hg] at hp; exact Nat.add_left_cancel hp
  have hs : q.gsize L = q.gsize L' := by unfold Call.gsize; rw [hg]
  have hr : q.grem L = q.grem L' := by
    rw [← Nat.div_add_mod (q.grem L) (q.gsize L), ← Nat.div_add_mod (q.grem L') (q.gsize L'), hm, hs]
    unfold Call.tileX at hx; rw [hs] at hx; rw [hx]
  rw [← h1, ← h1', hg, hr]
theorem row0_lt (h : Setup k d q) : q.row0 L < q.queries := by
  have := h.host.sizes.2.2.1
  unfold Call.row0 Call.blocks; omega

/-! ## Quotients by the host's dividers -/

/-- A shift taken from a divider: `cvt.u32.u16`. -/
theorem cvt_field {a o s : Nat} (e : s = AluOp.apply (.cvt 32 16 false) [a.field o 1]) : s = a.field o 1 := by
  have : a.field o 1 < 256 := Nat.mod_lt _ (by decide)
  rw [e, a_cvt]; omega

/-- The five lines of a division by `D`. The factors of the first stand in either order. -/
theorem quot {a D n s1 s2 m u v w r : Nat} (hD : Divides a D) (hn : n < 2 ^ 31) (h1 : s1 = a.field 8 1) (h2 : s2 = a.field 9 1)
    (e1 : m = AluOp.apply (.mulHi 32 false) [n, a.field 4 4] ∨ m = AluOp.apply (.mulHi 32 false) [a.field 4 4, n]) (e2 : u = AluOp.apply (.sub 32) [n, m]) (e3 : v = AluOp.apply (.shr 32 false) [u, s1])
    (e4 : w = AluOp.apply (.add 32) [v, m]) (e5 : r = AluOp.apply (.shr 32 false) [w, s2]) : r = n / D := by
  obtain ⟨-, h⟩ := hD
  have h := h n hn
  have hm4 : a.field 4 4 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have b1 : a.field 8 1 < 256 := Nat.mod_lt _ (by decide)
  have b2 : a.field 9 1 < 256 := Nat.mod_lt _ (by decide)
  generalize a.field 4 4 = M at *
  have hm : m = n * M / 2 ^ 32 := by
    have key : ∀ x y : Nat, x < 2 ^ 32 → y < 2 ^ 32 → AluOp.apply (.mulHi 32 false) [x, y] = x * y / 2 ^ 32 := fun x y hx hy => by
      change ofInt 32 (((x % 2 ^ 32 * (y % 2 ^ 32) : Nat) : Int) / 2 ^ 32) = _
      rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, show ((x * y : Nat) : Int) / 2 ^ 32 = ((x * y / 2 ^ 32 : Nat) : Int) by push_cast; rfl]
      refine ofInt_nat (Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' hx hy))
    rcases e1 with e | e
    · rw [e, key _ _ (by omega) hm4]
    · rw [e, key _ _ hm4 (by omega), Nat.mul_comm]
  have mn : n * M / 2 ^ 32 ≤ n := Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ hm4.le)
  have shr : ∀ x s : Nat, x < 2 ^ 32 → s < 256 → AluOp.apply (.shr 32 false) [x, s] = x / 2 ^ s := fun x s hx hs => by
    rw [a_shr_div (P := 2 ^ Nat.min s 32) (by rw [Nat.mod_eq_of_lt (by omega)]), Nat.mod_eq_of_lt hx]
    rcases Nat.le_total s 32 with hs | hs
    · rw [show Nat.min s 32 = s from Nat.min_eq_left hs]
    · rw [show Nat.min s 32 = 32 from Nat.min_eq_right hs, Nat.div_eq_of_lt hx, Nat.div_eq_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hs))]
  generalize n * M / 2 ^ 32 = T at *
  subst hm
  have hv : v = (n - m) / 2 ^ a.field 8 1 := by rw [e3, h1, e2, a_sub_nat mn (by omega), shr _ _ (by omega) b1]
  have hle : v ≤ n - m := hv ▸ Nat.div_le_self _ _
  rw [e5, e4, a_add, Nat.mod_eq_of_lt (by omega), h2, shr _ _ (by omega) b2, hv, Nat.add_comm]
  exact h

/-! ## From a block's number to its tile -/

/-- A block's number from its place in the grid (as at line 190). -/
theorem blockNo (h : Setup k d q) (hc : c < q.nblocks) {l1 l2 : Nat} (e1 : l1 = AluOp.apply (.madLo 32) [q.heads, c / (q.blocks * q.heads), c / q.blocks % q.heads])
    (e2 : l2 = AluOp.apply (.madLo 32) [l1, q.blocks, c % q.blocks]) : l2 = c := by
  have hz : c / (q.blocks * q.heads) = c / q.blocks / q.heads := (Nat.div_div_eq_div_mul ..).symm
  have hc' := nblocks_lt h
  have e : c / q.blocks ≤ c := Nat.div_le_self _ _
  rw [hz, a_mad, Nat.div_add_mod, Nat.mod_eq_of_lt (by omega)] at e1
  rw [e2, e1, a_mad, Nat.mul_comm, Nat.div_add_mod, Nat.mod_eq_of_lt (by omega)]

/-- The same where the place was moved first (line 4445). -/
theorem number_mov (h : Setup k d q) (hc : c < q.nblocks) {x y z l1 l2 : Nat} (hz : z = AluOp.apply .mov [c / (q.blocks * q.heads)]) (hy : y = AluOp.apply .mov [c / q.blocks % q.heads]) (hx : x = AluOp.apply .mov [c % q.blocks])
    (e1 : l1 = AluOp.apply (.madLo 32) [q.heads, z, y]) (e2 : l2 = AluOp.apply (.madLo 32) [l1, q.blocks, x]) : l2 = c := by
  rw [a_mov] at hx hy hz; subst hx hy hz; exact blockNo h hc e1 e2

/-- The tile in its head (as at lines 194-212 with `mulHi` one way round, 285-303 with it the other): a group's number `g`, the tile in the group `rm`, whether the group is a full one `cc`, and `x`. `hl` is `blockNo`'s or `told_block`'s; the shifts `s1 s2` are divider 22's, by `cvt_field`. -/
theorem tile_x (h : Setup k d q) (hL : L < q.nblocks) {l s1 s2 m1 u1 v1 w1 g p1 rm cc mu sb sa t1 t2 m2 u2 v2 w2 x : Nat} (hl : l = L) (h1 : s1 = (k.arg 22).field 8 1) (h2 : s2 = (k.arg 22).field 9 1)
    (e1 : m1 = AluOp.apply (.mulHi 32 false) [l, (k.arg 22).field 4 4] ∨ m1 = AluOp.apply (.mulHi 32 false) [(k.arg 22).field 4 4, l]) (e2 : u1 = AluOp.apply (.sub 32) [l, m1]) (e3 : v1 = AluOp.apply (.shr 32 false) [u1, s1])
    (e4 : w1 = AluOp.apply (.add 32) [v1, m1]) (e5 : g = AluOp.apply (.shr 32 false) [w1, s2]) (e6 : p1 = AluOp.apply (.mulLo 32) [g, q.group * q.blocks]) (e7 : rm = AluOp.apply (.sub 32) [l, p1])
    (e8 : cc = AluOp.apply (.setp .lt 32 true) [g, q.pairs / q.group]) (e9 : mu = AluOp.apply .selp [(k.arg 20).field 4 4, (k.arg 24).field 4 4, cc])
    (e10 : sb = AluOp.apply .selp [(k.arg 20).field 9 1, (k.arg 24).field 9 1, cc]) (e11 : sa = AluOp.apply .selp [(k.arg 20).field 8 1, (k.arg 24).field 8 1, cc])
    (e12 : t1 = AluOp.apply (.cvt 32 16 false) [sa]) (e13 : t2 = AluOp.apply (.cvt 32 16 false) [sb]) (e14 : m2 = AluOp.apply (.mulHi 32 false) [mu, rm]) (e15 : u2 = AluOp.apply (.sub 32) [rm, m2])
    (e16 : v2 = AluOp.apply (.shr 32 false) [u2, t1]) (e17 : w2 = AluOp.apply (.add 32) [v2, m2]) (e18 : x = AluOp.apply (.shr 32 false) [w2, t2]) :
    x = q.tileX L ∧ g = q.gid L ∧ rm = q.grem L ∧ cc = ind (q.gid L < q.pairs / q.group) := by
  rw [hl] at e1 e2 e7
  obtain ⟨-, dB, dG, dT, dR⟩ := h.host.dividers
  obtain ⟨t1', -, -, -, -⟩ := tile_parts h hL
  have hL' := nblocks_lt h
  have hg : g = q.gid L := quot dT (by omega) h1 h2 e1 e2 e3 e4 e5
  have hrm : rm = q.grem L := by
    rw [e7, e6, hg, a_mul]
    unfold Call.gid Call.grem
    have a1 := Nat.div_add_mod L (q.group * q.blocks)
    rw [Nat.mul_comm] at a1
    generalize L / (q.group * q.blocks) * (q.group * q.blocks) = A at *
    rw [Nat.mod_eq_of_lt (by omega), a_sub_nat (by omega) (by omega)]; omega
  have hgl : q.gid L ≤ L := Nat.div_le_self _ _
  have hrl : q.grem L ≤ L := Nat.mod_le _ _
  have hf : q.pairs / q.group < 2 ^ 31 := lt_of_le_of_lt (Nat.div_le_self _ _) (pairs_small h)
  have hcc : cc = ind (q.gid L < q.pairs / q.group) := by rw [e8, hg, a_lts, toInt_small (by omega), toInt_small hf]; simp only [Int.ofNat_lt]
  refine ⟨?_, hg, hrm, hcc⟩
  rw [hcc, a_sel_ind] at e9 e10 e11
  unfold Call.tileX Call.gsize
  rw [hrm] at e14 e15
  split <;> rename_i hs <;> simp only [hs, ↓reduceIte] at e9 e10 e11 <;> subst e9 e10 e11
  · exact quot dG (by omega) (cvt_field e12) (cvt_field e13) (.inr e14) e15 e16 e17 e18
  · exact quot dR (by omega) (cvt_field e12) (cvt_field e13) (.inr e14) e15 e16 e17 e18

/-- The sequence `b` and the head `hh` (as at lines 202 and 213-224, 293 and 304-313); `hx` is what `tile_x` gives. The shifts `s1 s2` are divider 18's. -/
theorem tile_hb (h : Setup k d q) (hL : L < q.nblocks) {x g rm cc gs p2 rr pr s1 s2 m u v w b p3 hh : Nat} (hx : x = q.tileX L ∧ g = q.gid L ∧ rm = q.grem L ∧ cc = ind (q.gid L < q.pairs / q.group)) (h1 : s1 = (k.arg 18).field 8 1) (h2 : s2 = (k.arg 18).field 9 1)
    (e1 : gs = AluOp.apply .selp [q.group, max (q.pairs % q.group) 1, cc]) (e2 : p2 = AluOp.apply (.mulLo 32) [x, gs]) (e3 : rr = AluOp.apply (.sub 32) [rm, p2])
    (e4 : pr = AluOp.apply (.madLo 32) [g, q.group, rr]) (e5 : m = AluOp.apply (.mulHi 32 false) [pr, (k.arg 18).field 4 4]) (e6 : u = AluOp.apply (.sub 32) [pr, m]) (e7 : v = AluOp.apply (.shr 32 false) [u, s1])
    (e8 : w = AluOp.apply (.add 32) [v, m]) (e9 : b = AluOp.apply (.shr 32 false) [w, s2]) (e10 : p3 = AluOp.apply (.mulLo 32) [b, q.heads]) (e11 : hh = AluOp.apply (.sub 32) [pr, p3]) :
    b = q.tileB L ∧ hh = q.tileH L := by
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hx
  obtain ⟨-, dB, dG, dT, dR⟩ := h.host.dividers
  obtain ⟨-, -, t3, -, -⟩ := tile_parts h hL
  have t3 : q.pair_ L < q.pairs := t3
  have hL' := nblocks_lt h
  have hps := pairs_small h
  have hrl : q.grem L ≤ L := Nat.mod_le _ _
  have hgs : gs = q.gsize L := by rw [e1, a_sel_ind]; rfl
  have hrr : rr = q.grem L % q.gsize L := by
    rw [e3, e2, hgs, a_mul]
    have a1 := Nat.div_add_mod (q.grem L) (q.gsize L)
    rw [Nat.mul_comm] at a1
    unfold Call.tileX
    generalize q.grem L / q.gsize L * q.gsize L = A at *
    rw [Nat.mod_eq_of_lt (by omega), a_sub_nat (by omega) (by omega)]; omega
  have hpr : pr = q.pair_ L := by rw [e4, hrr, a_mad]; exact Nat.mod_eq_of_lt (show q.pair_ L < _ by omega)
  rw [hpr] at e5 e6 e11
  have hb : b = q.tileB L := quot dB (by omega) h1 h2 (.inl e5) e6 e7 e8 e9
  refine ⟨hb, ?_⟩
  rw [e11, e10, hb, a_mul]
  unfold Call.tileB Call.tileH
  have a1 := Nat.div_add_mod (q.pair_ L) q.heads
  rw [Nat.mul_comm] at a1
  generalize q.pair_ L / q.heads * q.heads = A at *
  rw [Nat.mod_eq_of_lt (by omega), a_sub_nat (by omega) (by omega)]; omega

/-! ## The tile's rows, and the blocks of keys that they reach -/

/-- The first row (as at lines 234-236, 398-400, 5755-5757 and 4547), and the first of its second half. -/
theorem row0_ (h : Setup k d q) (hL : L < q.nblocks) {x n a r : Nat} (hx : x = q.tileX L) (e1 : n = AluOp.apply (.not 32) [x]) (e2 : a = AluOp.apply (.add 32) [q.blocks, n]) (e3 : r = AluOp.apply (.shl 32) [a, 8]) : r = q.row0 L := by
  subst hx
  have hx := tileX_lt h hL
  have hb := blocks_small h
  have hr := row0_lt (L := L) h
  have := h.host.words.1
  rw [a_not] at e1
  rw [a_add] at e2
  rw [e3, a_shl (P := 256) (by decide)]
  unfold Call.row0 at hr ⊢
  omega
theorem row0_or (h : Setup k d q) : AluOp.apply (.or 32) [q.row0 L, 128] = q.row0 L + 128 := by
  have hr := row0_lt (L := L) h
  have := h.host.words.1
  have e : q.row0 L ||| 128 = q.row0 L + 128 := by
    unfold Call.row0
    have := Nat.two_pow_add_eq_or_of_lt (i := 8) (b := 128) (by decide) (q.blocks - 1 - q.tileX L)
    exact this.symm
  change (q.row0 L ||| 128) % 2 ^ 32 = _
  rw [e]; omega
theorem row0_add (h : Setup k d q) : AluOp.apply (.add 32) [q.row0 L, 128] = q.row0 L + 128 := by
  have hr := row0_lt (L := L) h
  have := h.host.words.1
  rw [a_add]; omega

/-- The keys from the first to the tile's last row, if the last rows of queries and keys stand together. May be negative. -/
def Call.span_ (q : Call) (L : Nat) : Int := (q.keys : Int) - q.queries + 256 * (q.blocks - q.tileX L : Nat)
theorem reach_eq : q.reach L = min (((q.keys : Int) + 127) / 128) ((q.span_ L + 127) / 128) := rfl
theorem span_fits (h : Setup k d q) : Fits32 (q.span_ L) ∧ Fits32 (q.span_ L - 256) := by
  have := h.host.words; have := h.host.sizes
  unfold Fits32 Call.span_ Call.blocks; omega
theorem reach_fits (h : Setup k d q) : -2 ^ 24 + 2 ≤ q.reach L ∧ q.reach L ≤ 2 ^ 24 := by
  have := h.host.words; have := h.host.sizes; have := span_fits (L := L) h
  rw [reach_eq]; unfold Fits32 at this; omega
theorem keys_wd (h : Setup k d q) : q.keys = wd q.keys ∧ Fits32 q.keys := by
  have := h.host.words
  exact ⟨(wd_nat (by omega)).symm, by unfold Fits32; omega⟩

/-- As at lines 389 and 401-403. -/
theorem span_wd (h : Setup k d q) (hL : L < q.nblocks) {x a s t r : Nat} (hx : x = q.tileX L) (e1 : a = AluOp.apply (.sub 32) [q.keys, q.queries]) (e2 : s = AluOp.apply (.sub 32) [q.blocks, x]) (e3 : t = AluOp.apply (.shl 32) [s, 8])
    (e4 : r = AluOp.apply (.add 32) [a, t]) : r = wd (q.span_ L) := by
  subst hx
  have hx := tileX_lt h hL
  have hb := blocks_small h
  have w := h.host.words
  have k1 : q.queries = wd q.queries := (wd_nat (by omega)).symm
  have k2 : q.blocks = wd q.blocks := (wd_nat (by omega)).symm
  have k3 : q.tileX L = wd (q.tileX L) := (wd_nat (by omega)).symm
  rw [(keys_wd h).1, k1, wd_sub] at e1
  rw [k2, k3, wd_sub] at e2
  rw [e2, wd_shl _ (by decide)] at e3
  rw [e4, e1, e3, wd_add]
  congr 1; unfold Call.span_; omega

/-- What the first three lines of a signed division by 128 add. -/
theorem bias {D : Int} {n a u s : Nat} (hn : n = wd D) (hD : Fits32 D) (e1 : a = AluOp.apply (.shr 32 true) [n, 31]) (e2 : u = AluOp.apply (.shr 32 false) [a, 25]) (e3 : s = AluOp.apply (.add 32) [n, u]) :
    -2 ^ 31 ≤ D + (if D < 0 then 127 else 0) ∧ D + (if D < 0 then 127 else 0) < 2 ^ 31 ∧ s = wd (D + if D < 0 then 127 else 0) := by
  obtain ⟨h1, h2⟩ := hD
  refine ⟨by split <;> omega, by split <;> omega, ?_⟩
  rw [hn, wd_sar ⟨h1, h2⟩ (by decide)] at e1
  have hu : u = wd (if D < 0 then 127 else 0) := by
    rw [e2, e1]
    by_cases h0 : D < 0
    · rw [show D / 2 ^ 31 = -1 by omega, ite_eq_left h0]; rfl
    · rw [show D / 2 ^ 31 = 0 by omega, ite_eq_right h0]; rfl
  rw [e3, hn, hu, wd_add]

/-- How many blocks of 128 hold `D` (as at lines 374-383, with `keys_wd`, and 404-413). -/
theorem ceil128 {D : Int} {n a u s r l t p c i o : Nat} (hn : n = wd D) (hD : Fits32 D) (e1 : a = AluOp.apply (.shr 32 true) [n, 31]) (e2 : u = AluOp.apply (.shr 32 false) [a, 25]) (e3 : s = AluOp.apply (.add 32) [n, u])
    (e4 : r = AluOp.apply (.shr 32 true) [s, 7]) (e5 : l = AluOp.apply (.and 32) [s, 4294967168]) (e6 : t = AluOp.apply (.setp .ne 32 false) [n, l]) (e7 : p = AluOp.apply (.setp .gt 32 true) [n, 4294967295])
    (e8 : c = AluOp.apply (.and 1) [p, t]) (e9 : i = AluOp.apply .selp [1, 0, c]) (e10 : o = AluOp.apply (.add 32) [r, i]) : o = wd ((D + 127) / 128) := by
  obtain ⟨h1, h2⟩ := hD
  obtain ⟨n1, n2, rfl⟩ := bias hn ⟨h1, h2⟩ e1 e2 e3
  rw [wd_sar ⟨by omega, by omega⟩ (by decide)] at e4
  have hl : l = wd ((D + if D < 0 then 127 else 0) / 128 * 128) := by
    have low : ∀ x < 2 ^ 32, x &&& 4294967168 = x / 128 * 128 := fun x hx => by
      refine Nat.eq_of_testBit_eq fun i => ?_
      rw [Nat.testBit_and, show 4294967168 = (2 ^ 25 - 1) * 2 ^ 7 from rfl, show x / 128 * 128 = x / 2 ^ 7 * 2 ^ 7 from rfl, Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow, Nat.testBit_two_pow_sub_one, Nat.testBit_div_two_pow]
      by_cases h7 : 7 ≤ i
      · by_cases h32 : i < 32
        · simp [h7, show i - 7 < 25 by omega, show i - 7 + 7 = i by omega]
        · simp [Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt h32))), h7, show i - 7 + 7 = i by omega]
      · simp [h7]
    rw [e5, show AluOp.apply (.and 32) [wd (D + if D < 0 then 127 else 0), 4294967168] = (wd (D + if D < 0 then 127 else 0) &&& 4294967168) % 2 ^ 32 from rfl, low _ (wd_lt32 _)]
    unfold wd ofInt; omega
  have hm : Fits32 ((D + if D < 0 then 127 else 0) / 128 * 128) := by unfold Fits32; split <;> omega
  rw [hn, hl, wd_ne ⟨h1, h2⟩ hm] at e6
  rw [hn, show (4294967295 : Nat) = wd (-1) from rfl, wd_gt ⟨h1, h2⟩ (by decide)] at e7
  rw [e7, e6, ind_and] at e8
  rw [e8, a_sel_ind] at e9
  have hi : i = wd (if -1 < D ∧ D ≠ (D + if D < 0 then 127 else 0) / 128 * 128 then 1 else 0) := by
    have : ∀ (P : Prop) [Decidable P], (if P then 1 else 0 : Nat) = wd (if P then 1 else 0) := fun P _ => by split <;> rfl
    rw [e9]; exact this _
  rw [e10, e4, hi, wd_add]
  congr 1
  by_cases h0 : D < 0
  · simp only [h0, ↓reduceIte]; rw [ite_eq_right (by omega)]; omega
  · simp only [h0, ↓reduceIte]; split <;> omega

/-- As at lines 414, 829, 1458, 4562. -/
theorem reach_wd (h : Setup k d q) {a b r : Nat} (ha : a = wd (((q.keys : Int) + 127) / 128)) (hb : b = wd ((q.span_ L + 127) / 128)) (e : r = AluOp.apply (.min 32 true) [a, b]) : r = wd (q.reach L) := by
  subst ha hb e
  have w := h.host.words; have s := (span_fits (L := L) h).1; have := h.host.sizes
  unfold Fits32 at s
  rw [wd_min (by unfold Fits32; omega) (by unfold Fits32; omega), reach_eq]

/-- The blocks of keys that the causal mask does not cut (as at lines 2559-2564). -/
def Call.whole_ (q : Call) (L : Nat) : Int := max 0 ((q.span_ L - 256) / 128)
theorem whole_wd (h : Setup k d q) {m n a u s r o : Nat} (hm : m = wd (q.span_ L)) (e0 : n = AluOp.apply (.add 32) [m, 4294967040]) (e1 : a = AluOp.apply (.shr 32 true) [n, 31]) (e2 : u = AluOp.apply (.shr 32 false) [a, 25])
    (e3 : s = AluOp.apply (.add 32) [n, u]) (e4 : r = AluOp.apply (.shr 32 true) [s, 7]) (e5 : o = AluOp.apply (.max 32 true) [r, 0]) : o = wd (q.whole_ L) := by
  subst hm
  have hD := (span_fits (L := L) h).2
  have e0 : n = wd (q.span_ L - 256) := by rw [e0, show (4294967040 : Nat) = wd (-256) from rfl, wd_add]; rfl
  obtain ⟨n1, n2, rfl⟩ := bias e0 hD e1 e2 e3
  obtain ⟨h1, h2⟩ := hD
  rw [wd_sar ⟨by omega, by omega⟩ (by decide)] at e4
  rw [e5, e4, show (0 : Nat) = wd 0 from rfl, wd_max (by unfold Fits32; split <;> omega) (by decide)]
  congr 1; unfold Call.whole_; split <;> omega
theorem whole_fits (h : Setup k d q) : 0 ≤ q.whole_ L ∧ q.whole_ L ≤ 2 ^ 24 := by
  have := (span_fits (L := L) h).2
  unfold Fits32 at this; unfold Call.whole_; omega

/-! ### What the loops count

With `r = wd (q.reach L)`: `r - 1`, `r - 2`, `r - 2 - i`, `-r` are by `wd_dec`, `wd_dec2`, `wd_sub` (with `(wd_nat _).symm : i = wd i`), `wd_neg`, and the comparisons `wd_lt`, `wd_ne`, whose bounds are `reach_fits`, `whole_fits` and `omega`.
-/

/-- A tile whose rows reach fewer than two blocks of keys visits one; else as many as they reach. -/
theorem visits_one (hr : q.reach L < 2) : q.visits_ L = 1 := by unfold Call.visits_; omega
theorem visits_more (hr : ¬q.reach L < 2) : (q.visits_ L : Int) = q.reach L := by unfold Call.visits_; omega
/-- The two loops of the scores' warps: `cutBy` blocks (line 2565, 3694), none if that is below 1; then the lesser of `reach - 1` and `whole_` (line 3698), none if that is below 1; together all but the first. -/
theorem cutBy_eq : (q.cutBy L : Int) = max 0 (q.reach L - 1 - q.whole_ L) := by
  change ((q.reach L - 1 - q.whole_ L).toNat : Int) = _; omega
theorem cut_whole : (q.visits_ L : Int) - 1 = q.cutBy L + max 0 (min (q.reach L - 1) (q.whole_ L)) := by
  rw [cutBy_eq]; unfold Call.visits_ Call.whole_; omega

/-- The first key of a block: the loader's `(reach - 1) * 128` (line 429) and `(reach - 2 - i) * 128` (line 575). -/
theorem key0_first : AluOp.apply (.shl 32) [wd (q.reach L - 1), 7] = wd (q.key0 L 0) := by rw [wd_shl _ (by decide)]; congr 1; unfold Call.key0; omega
theorem key0_next (i : Nat) : AluOp.apply (.shl 32) [wd (q.reach L - 2 - i), 7] = wd (q.key0 L (i + 1)) := by rw [wd_shl _ (by decide)]; congr 1; unfold Call.key0; push_cast; omega
theorem key0_toInt (h : Setup k d q) {j : Nat} (hj : j < q.visits_ L) : toInt 32 (wd (q.key0 L j)) = q.key0 L j := by
  have := reach_fits (L := L) h
  refine toInt_wd ?_
  unfold Call.visits_ at hj; unfold Fits32 Call.key0; omega

/-! ## The scheduler's answer

After `Go.told` the two registers are `r % 2 ^ 64` and `r / 2 ^ 64 % 2 ^ 64` with `r = W.resp t`.
-/

/-- The handle that the text puts together, for `Go.query` and `Go.which`. -/
theorem told_pack (r : Nat) : AluOp.apply (.pack 64) [r % 2 ^ 64, r / 2 ^ 64 % 2 ^ 64] = r % 2 ^ 128 := by
  change r % 2 ^ 64 % 2 ^ 64 + 2 ^ 64 * (r / 2 ^ 64 % 2 ^ 64 % 2 ^ 64) = _
  omega
/-- The flag that `Go.query` gives, and what the text makes of it before each `Go.which`. -/
theorem flag_sel (b : Bool) : AluOp.apply .selp [1, 0, b.toNat] = b.toNat := by cases b <;> rfl
theorem flag_ne (b : Bool) : AluOp.apply (.setp .ne 32 false) [b.toNat, 0] = b.toNat := by cases b <;> rfl
theorem flag_which {v : Nat} : (v.testBit 64).toNat ≠ 0 → v.testBit 64 = true := by cases v.testBit 64 <;> simp

theorem answer_some {K : Clusters} {r c' : Nat} (h : clcAnswer K r = some (some c')) : r.testBit 64 = true ∧ bits r 0 32 + K.grid.1 * (bits r 32 16 + K.grid.2.1 * bits r 48 16) = c' := by
  unfold clcAnswer at h
  simp only [clcField, clcSuccess, linearIndex] at h
  split at h
  · cases h
  cases h1 : r.testBit 64 <;> simp only [h1, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, reduceCtorEq] at h
  exact ⟨rfl, Option.some.inj (Option.some.inj (Option.ite_none_right_eq_some.1 h).2)⟩
theorem answer_none {K : Clusters} {r : Nat} (h : clcAnswer K r = some none) : r.testBit 64 = false := by
  unfold clcAnswer at h
  simp only [clcField, clcSuccess, linearIndex] at h
  split at h
  · cases h
  cases h1 : r.testBit 64
  · rfl
  simp only [h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  cases (Option.ite_none_right_eq_some.1 h).2

variable {W : World} {t : Nat}
/-- There is another tile just if the answer names one. -/
theorem told_flag (hW : W.Lawful k q c) (ht : t < W.T) : ((W.resp t % 2 ^ 128).testBit 64).toNat = ind (t + 1 < W.T) := by
  rw [Nat.testBit_mod_two_pow]
  by_cases e : t + 1 < W.T
  · obtain ⟨c', -, hc⟩ := hW.yes t e
    rw [ind_one e, (answer_some hc).1]; rfl
  · have := hW.no
    rw [show W.T - 1 = t by omega] at this
    rw [ind_zero e, answer_none this]; rfl
/-- The next tile's number from the three registers of `Go.which` (as at lines 283-284); after a refusal it is 0, a tile like any. -/
theorem told_block (h : Setup k d q) {c' : Nat} (hW : W.Lawful k q c') (ht : t < W.T) {w x y z l1 l2 : Nat} (hw : w = ((W.resp t % 2 ^ 128).testBit 64).toNat) (hx : x = if w = 0 then 0 else bits (W.resp t % 2 ^ 128) 0 32)
    (hy : y = if w = 0 then 0 else bits (W.resp t % 2 ^ 128) 32 16) (hz : z = if w = 0 then 0 else bits (W.resp t % 2 ^ 128) 48 16) (e1 : l1 = AluOp.apply (.madLo 32) [z, q.heads, y])
    (e2 : l2 = AluOp.apply (.madLo 32) [l1, q.blocks, x]) : l2 = W.block k c (t + 1) ∧ W.block k c (t + 1) < q.nblocks := by
  have hf := hw.trans (told_flag hW ht)
  by_cases e : t + 1 < W.T
  · obtain ⟨c', hc', hc⟩ := hW.yes t e
    have hb : W.block k c (t + 1) = c' := by change ((clcAnswer k.clusters (W.resp t)).bind id).getD 0 = _; rw [hc]; rfl
    have hn := nblocks_lt h
    rw [ind_one e] at hf
    obtain ⟨-, hc2⟩ := answer_some hc
    simp only [KLaunch.clusters, h.host.grid] at hc2
    have hwe : ∀ lo wi, lo + wi ≤ 128 → bits (W.resp t % 2 ^ 128) lo wi = bits (W.resp t) lo wi := fun lo wi hl => by
      unfold bits
      refine Nat.eq_of_testBit_eq fun i => ?_
      simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
      by_cases hi : i < wi
      · simp [hi, show i + lo < 128 by omega]
      · simp [hi]
    simp only [hf, Nat.one_ne_zero, ↓reduceIte] at hx hy hz
    rw [hwe _ _ (by decide)] at hx hy hz
    have hz' : z * q.heads + y ≤ (z * q.heads + y) * q.blocks := Nat.le_mul_of_pos_right _ h.blocks_pos
    have e3 : (z * q.heads + y) * q.blocks + x = c' := by rw [hx, hy, hz, ← hc2]; ring
    rw [a_mad, Nat.mod_eq_of_lt (by omega)] at e1
    rw [e2, e1, a_mad, e3, hb]
    exact ⟨Nat.mod_eq_of_lt (by omega), hc'⟩
  · have hc := hW.no
    rw [show W.T - 1 = t by omega] at hc
    have hb : W.block k c (t + 1) = 0 := by change ((clcAnswer k.clusters (W.resp t)).bind id).getD 0 = _; rw [hc]; rfl
    rw [ind_zero e] at hf
    simp only [hf, ↓reduceIte] at hx hy hz
    subst hx hy hz
    rw [hb, e2, e1]
    have p : 0 < q.nblocks := Nat.mul_pos (Nat.mul_pos h.blocks_pos h.host.sizes.2.1) h.host.sizes.1
    exact ⟨by simp [a_mad], p⟩

/-- The flag of an answer, and a number that `Go.which` takes from it. -/
def flagOf (r : Nat) : Nat := ((r % 2 ^ 128).testBit 64).toNat
def crd (r lo wi : Nat) : Nat := if flagOf r = 0 then 0 else bits (r % 2 ^ 128) lo wi
theorem flagOf_eq (hW : W.Lawful k q c) (ht : t < W.T) : flagOf (W.resp t) = ind (t + 1 < W.T) := told_flag hW ht
theorem crd_block (h : Setup k d q) {c' : Nat} (hW : W.Lawful k q c') (ht : t < W.T) {l1 l2 : Nat} (e1 : l1 = AluOp.apply (.madLo 32) [crd (W.resp t) 48 16, q.heads, crd (W.resp t) 32 16])
    (e2 : l2 = AluOp.apply (.madLo 32) [l1, q.blocks, crd (W.resp t) 0 32]) : l2 = W.block k c (t + 1) ∧ W.block k c (t + 1) < q.nblocks :=
  told_block h hW ht rfl rfl rfl rfl e1 e2

/-- **An answer read**: the 16 lines from its load on (as at 266-281, 658-673, 1330-1345, 4378-4393, 5783-5798), every line by `rfl`, `hd` by `decide`. -/
theorem Go.answer (h : Setup k d q) {t : Thread k} {n pc m tt j sn : Nat} {b : Regs} {F : List Entry} {a : Src Reg} {r lo hi v0 c s v1 g1 x v2 g2 y v3 g3 z : Nat} (hp : Nat.blt (pc + 15) 5840 = true)
    (c0 : line pc = (none, .ld .weak (.sp .shared) 8 [lo, hi] a)) (c1 : line (pc + 1) = (none, .alu (.pack 64) v0 [.reg lo, .reg hi])) (c2 : line (pc + 2) = (none, .clcQuery c (.reg v0) 64 none))
    (c3 : line (pc + 3) = (none, .alu .selp s [.imm 1, .imm 0, .reg c]))
    (c4 : line (pc + 4) = (none, .alu (.pack 64) v1 [.reg lo, .reg hi])) (c5 : line (pc + 5) = (none, .alu (.setp .ne 32 false) g1 [.reg s, .imm 0])) (c6 : line (pc + 6) = (none, .alu .mov x [.imm 0]))
    (c7 : line (pc + 7) = (some (g1, true), .clcQuery x (.reg v1) 64 (some (0, 32))))
    (c8 : line (pc + 8) = (none, .alu (.pack 64) v2 [.reg lo, .reg hi])) (c9 : line (pc + 9) = (none, .alu (.setp .ne 32 false) g2 [.reg s, .imm 0])) (c10 : line (pc + 10) = (none, .alu .mov y [.imm 0]))
    (c11 : line (pc + 11) = (some (g2, true), .clcQuery y (.reg v2) 64 (some (32, 16))))
    (c12 : line (pc + 12) = (none, .alu (.pack 64) v3 [.reg lo, .reg hi])) (c13 : line (pc + 13) = (none, .alu (.setp .ne 32 false) g3 [.reg s, .imm 0])) (c14 : line (pc + 14) = (none, .alu .mov z [.imm 0]))
    (c15 : line (pc + 15) = (some (g3, true), .clcQuery z (.reg v3) 64 (some (48, 16))))
    (hd : [lo, hi, v0, c, s, v1, g1, x, v2, g2, y, v3, g3, z].Nodup) (ha : opd 0 b a = some (adr answerAt))
    (cont : Go k d q t n (pc + 16) m ((z, crd r 48 16) :: (z, 0) :: (g3, flagOf r) :: (v3, r % 2 ^ 128) :: (y, crd r 32 16) :: (y, 0) :: (g2, flagOf r) :: (v2, r % 2 ^ 128) :: (x, crd r 0 32) :: (x, 0) :: (g1, flagOf r) :: (v1, r % 2 ^ 128) ::
      (s, flagOf r) :: (c, flagOf r) :: (v0, r % 2 ^ 128) :: (hi, r / 2 ^ 64 % 2 ^ 64) :: (lo, r % 2 ^ 64) :: b) F) :
    Go k d q t (n + 16) pc m b (⟨tt, j, sn, .told r⟩ :: F) := by
  have hp' : ∀ i ≤ 15, Nat.blt (pc + i) 5840 = true := fun i hi => by rw [Nat.blt_eq] at hp ⊢; omega
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true] at hd
  have nb : ∀ {a b : Nat}, (¬a = b) ↔ (a == b) = false := fun {a b} => by simp
  have lh := hd.1.1
  simp only [nb] at hd
  have sw := flag_which (v := r % 2 ^ 128)
  have fs : AluOp.apply .selp [1, 0, flagOf r] = flagOf r := flag_sel _
  have fn : AluOp.apply (.setp .ne 32 false) [flagOf r, 0] = flagOf r := flag_ne _
  have T := h.text t
  refine Go.told h (hp' 0 (by decide)) c0 lh ha ?_
  refine Flow.Go.alu T (hp' 1 (by decide)) c1 (ns := [r % 2 ^ 64, r / 2 ^ 64 % 2 ^ 64]) (by simp only [vals, opd, List.lookup_cons, hd, beq_self_eq_true]) rfl rfl (told_pack r) ?_
  refine Go.query h (v := r % 2 ^ 128) (hp' 2 (by decide)) c2 (by simp only [vals, opd, List.lookup_cons, hd, beq_self_eq_true]) ?_
  rw [← flagOf.eq_1]
  refine Flow.Go.alu T (hp' 3 (by decide)) c3 (ns := [1, 0, flagOf r]) (by simp only [vals, opd, List.lookup_cons, hd, beq_self_eq_true]) rfl rfl fs ?_
  refine Flow.Go.alu T (hp' 4 (by decide)) c4 (ns := [r % 2 ^ 64, r / 2 ^ 64 % 2 ^ 64]) (by simp only [vals, opd, List.lookup_cons, hd, beq_self_eq_true]) rfl rfl (told_pack r) ?_
  refine Flow.Go.alu T (hp' 5 (by decide)) c5 (ns := [flagOf r, 0]) (by simp only [vals, opd, List.lookup_cons, hd, beq_self_eq_true]) rfl rfl fn ?_
  refine Flow.Go.alu T (hp' 6 (by decide)) c6 (ns := [0]) rfl rfl rfl (w := 0) rfl ?_
  refine Go.which h (v := r % 2 ^ 128) (w := flagOf r) (hp' 7 (by decide)) c7 (by simp only [vals, opd, List.lookup_cons, hd, beq_self_eq_true]) (by simp only [vals, opd, List.lookup_cons, hd, beq_self_eq_true]) sw (by simp only [vals, opd, List.lookup_cons, hd, beq_self_eq_true]) ?_
  refine Flow.Go.alu T (hp' 8 (by decide)) c8 (ns := [r % 2 ^ 64, r / 2 ^ 64 % 2 ^ 64]) (by simp only [vals, opd, List.lookup_cons, hd, beq_self_eq_true]) rfl rfl (told_pack r) ?_
  refine Flow.Go.alu T (hp' 9 (by decide)) c9 (ns := [flagOf r, 0]) (by simp only [vals, opd, List.lookup_cons, hd, beq_self_eq_true]) rfl rfl fn ?_
  refine Flow.Go.alu T (hp' 10 (by decide)) c10 (ns := [0]) rfl rfl rfl (w := 0) rfl ?_
  refine Go.which h (v := r % 2 ^ 128) (w := flagOf r) (hp' 11 (by decide)) c11 (by simp only [vals, opd, List.lookup_cons, hd, beq_self_eq_true]) (by simp only [vals, opd, List.lookup_cons, hd, beq_self_eq_true]) sw (by simp only [vals, opd, List.lookup_cons, hd, beq_self_eq_true]) ?_
  refine Flow.Go.alu T (hp' 12 (by decide)) c12 (ns := [r % 2 ^ 64, r / 2 ^ 64 % 2 ^ 64]) (by simp only [vals, opd, List.lookup_cons, hd, beq_self_eq_true]) rfl rfl (told_pack r) ?_
  refine Flow.Go.alu T (hp' 13 (by decide)) c13 (ns := [flagOf r, 0]) (by simp only [vals, opd, List.lookup_cons, hd, beq_self_eq_true]) rfl rfl fn ?_
  refine Flow.Go.alu T (hp' 14 (by decide)) c14 (ns := [0]) rfl rfl rfl (w := 0) rfl ?_
  refine Go.which h (v := r % 2 ^ 128) (w := flagOf r) (hp' 15 (by decide)) c15 (by simp only [vals, opd, List.lookup_cons, hd, beq_self_eq_true]) (by simp only [vals, opd, List.lookup_cons, hd, beq_self_eq_true]) sw (by simp only [vals, opd, List.lookup_cons, hd, beq_self_eq_true]) ?_
  exact cont

/-! ## The way out -/

/-- A warp from the 12th on leaves by these lines. -/
theorem Go.leave_ (h : Setup k d q) {t : Thread k} {n m : Nat} {b : Regs} (hb : b.lookup 36 = some (wp t)) (hw : 12 ≤ wp t) : Go k d q t (n + 7) 1378 m b [] := by
  have := h.wp_lt t
  refine Go.keep (b' := [(36, wp t)]) ⟨hb, trivial⟩ ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 1) (by rw [a_gts, toInt_small (x := wp t) (by omega), toInt_small (x := 7) (by decide)]; exact ind_one (by omega)) ?_
  refine Flow.Go.taken (h.text t) rfl rfl rfl (by decide) ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 12) (by obtain e | e | e | e : wp t = 12 ∨ wp t = 13 ∨ wp t = 14 ∨ wp t = 15 := (by omega) <;> rw [e] <;> rfl) ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 1) rfl ?_
  exact Flow.Go.taken (h.text t) rfl rfl rfl (by decide) (Go.exit h rfl rfl)

/-- Steps enough: so many for each tile. -/
theorem enough_ge (h : Setup k d q) : 18000 * (q.nblocks + 1) ≤ enough q := by
  unfold enough
  calc _ = 6000 * ((q.nblocks + 1) * 3) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
end
end Lachesis.FA4Causal
