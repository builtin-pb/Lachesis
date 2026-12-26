import Kernels.TopkMask.Contract

/-! # From blocks and lanes to the words of the row

K34–113, K897–902. The row loop is bounded by `rounds` even in the
groups that stop early. The three blocks of a group divide each row
at multiples of four. The same cursor accounts for the vector passes
over the row and the scalar passes over the shared copy. -/

namespace Lachesis.TopkMask
open Front

def groups (ℓ : KLaunch) := min (148 / 3) (rows ℓ)
def rounds (ℓ : KLaunch) := (rows ℓ - 1 + groups ℓ) / groups ℓ
def row (ℓ : KLaunch) (a i : Nat) := i * groups ℓ + a

/-- The number of words of block `c` within its group, in %r6. -/
def span (ℓ : KLaunch) (c : Nat) :=
  min (c * chunk ℓ + chunk ℓ) (vocab ℓ) - c * chunk ℓ

/-- At visit `n` lane `t` starts here, counting from this block's first word. -/
def cursor (w t n : Nat) := w * t + 1024 * w * n

/-- `w` words per access. Every lane has at least one. -/
def visits (w L t : Nat) := (L - 1 - w * t) / (1024 * w) + 1

/-- Used for rows within a batch, groups of three blocks, blocks within
a row, lanes within a pass and words within a vector. -/
theorem index_inj {m i j p q : Nat} (hp : p < m) (hq : q < m)
    (e : i * m + p = j * m + q) : i = j ∧ p = q := by
  have h := congrArg (· / m) e
  rw [Nat.mul_comm i, Nat.mul_comm j, Nat.mul_add_div (by omega), Nat.mul_add_div (by omega),
    Nat.div_eq_of_lt hp, Nat.div_eq_of_lt hq, Nat.add_zero, Nat.add_zero] at h
  subst j
  exact ⟨rfl, Nat.add_left_cancel e⟩

theorem row_inj {ℓ : KLaunch} {a b i j : Nat} (ha : a < groups ℓ) (hb : b < groups ℓ)
    (e : row ℓ a i = row ℓ b j) : i = j ∧ a = b :=
  index_inj ha hb e

namespace Call

variable {state j : Nat} {g : Launched} (h : Call state j g)
include h

/-! ## Groups and rows -/

theorem groups_bounds : 1 ≤ groups g.ℓ ∧ groups g.ℓ ≤ 49 ∧ groups g.ℓ ≤ rows g.ℓ := by
  have := h.batch
  unfold groups
  omega

theorem grid_groups : g.ℓ.grid.1 = 3 * groups g.ℓ ∧ g.ℓ.grid.1 / 3 = groups g.ℓ ∧
    g.ℓ.grid.1 ≤ 147 := by
  have := h.groups_bounds
  rw [h.grid]
  change 3 * groups g.ℓ = _ ∧ 3 * groups g.ℓ / 3 = _ ∧ 3 * groups g.ℓ ≤ _
  omega

theorem group_block {a c : Nat} (ha : a < groups g.ℓ) (hc : c < 3) :
    a * 3 + c < g.ℓ.grid.1 ∧ (a * 3 + c) / 3 = a ∧ (a * 3 + c) % 3 = c := by
  have := h.grid_groups
  omega

theorem rounds_bounds :
    rows g.ℓ - 1 + groups g.ℓ ≤ 1072 ∧ 1 ≤ rounds g.ℓ ∧ rounds g.ℓ ≤ 21 := by
  have := h.batch
  unfold rounds groups
  by_cases h' : 49 ≤ rows g.ℓ
  · rw [Nat.min_eq_left h']
    omega
  · rw [Nat.min_eq_right (show rows g.ℓ ≤ 148 / 3 by omega),
        Nat.div_eq_of_lt_le (k := 1) (by omega) (by omega)]
    omega

/-- Even an iteration reaching the row test but skipping the body fits. -/
theorem row_bound {a i : Nat} (ha : a < groups g.ℓ) (hi : i < rounds g.ℓ) :
    row g.ℓ a i ≤ 1028 := by
  have := h.groups_bounds
  have hr := h.rounds_bounds
  have := Nat.mul_le_mul (show i ≤ 20 by omega) (show groups g.ℓ ≤ 49 by omega)
  unfold row
  omega

theorem round_of_row {a i : Nat} (hr : row g.ℓ a i < rows g.ℓ) : i < rounds g.ℓ := by
  have := h.groups_bounds.1
  unfold rounds
  rw [Nat.lt_div_iff_mul_lt this]
  unfold row at hr
  omega

theorem row_cover {r : Nat} (hr : r < rows g.ℓ) :
    r % groups g.ℓ < groups g.ℓ ∧ r / groups g.ℓ < rounds g.ℓ ∧
    row g.ℓ (r % groups g.ℓ) (r / groups g.ℓ) = r := by
  have eq : row g.ℓ (r % groups g.ℓ) (r / groups g.ℓ) = r := by
    unfold row
    rw [Nat.mul_comm, Nat.div_add_mod]
  exact ⟨Nat.mod_lt r h.groups_bounds.1, h.round_of_row (eq.symm ▸ hr), eq⟩

/-! ## The three pieces of a row -/

theorem chunk_bounds : 38396 ≤ chunk g.ℓ ∧ chunk g.ℓ ≤ 57588 ∧
    chunk g.ℓ % 4 = 0 ∧ vocab g.ℓ ≤ 3 * chunk g.ℓ ∧ 3 * chunk g.ℓ ≤ vocab g.ℓ + 8 := by
  have := h.width
  unfold chunk
  omega

theorem span_bounds {c : Nat} (hc : c < 3) :
    38388 ≤ span g.ℓ c ∧ span g.ℓ c ≤ 57588 ∧ span g.ℓ c % 4 = 0 := by
  have := h.chunk_bounds
  have hv := h.width
  have hm := Nat.mul_le_mul_right (chunk g.ℓ) (show c ≤ 2 by omega)
  have hd : c * chunk g.ℓ % 4 = 0 := by rw [Nat.mul_mod, this.2.2.1, Nat.mul_zero]
  unfold span
  omega

theorem span_end {c : Nat} (hc : c < 3) :
    c * chunk g.ℓ + span g.ℓ c = min (c * chunk g.ℓ + chunk g.ℓ) (vocab g.ℓ) := by
  have := h.chunk_bounds
  have hm := Nat.mul_le_mul_right (chunk g.ℓ) (show c ≤ 2 by omega)
  unfold span
  omega

omit h in
theorem span_le (ℓ : KLaunch) (c : Nat) : span ℓ c ≤ chunk ℓ := by
  unfold span
  omega

omit h in
theorem column_lt {ℓ : KLaunch} {c i : Nat} (hi : i < span ℓ c) :
    c * chunk ℓ + i < vocab ℓ := by
  unfold span at hi
  omega

theorem column_cover {x : Nat} (hx : x < vocab g.ℓ) :
    x / chunk g.ℓ < 3 ∧ x % chunk g.ℓ < span g.ℓ (x / chunk g.ℓ) ∧
    x / chunk g.ℓ * chunk g.ℓ + x % chunk g.ℓ = x := by
  have hc := h.chunk_bounds
  have pos : 0 < chunk g.ℓ := by omega
  have hm := Nat.mod_lt x pos
  have hd := Nat.div_add_mod x (chunk g.ℓ)
  rw [Nat.mul_comm] at hd
  rw [Nat.div_lt_iff_lt_mul pos]
  unfold span
  omega

omit h in
theorem column_inj {ℓ : KLaunch} {a b x y : Nat} (hx : x < span ℓ a) (hy : y < span ℓ b)
    (e : a * chunk ℓ + x = b * chunk ℓ + y) : a = b ∧ x = y :=
  index_inj (hx.trans_le (span_le ℓ _)) (hy.trans_le (span_le ℓ _)) e

/-! ## Element and byte offsets -/

theorem bytes_bound : 4 * rows g.ℓ * vocab g.ℓ ≤ 707641344 := by
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 4 h.batch.2) h.width.2.2

theorem word_bounds {r x : Nat} (hr : r < rows g.ℓ) (hx : x < vocab g.ℓ) :
    4 * r + 4 ≤ 4096 ∧ r * vocab g.ℓ < 2 ^ 32 ∧
    4 * (vocab g.ℓ * r + x) + 4 ≤ 4 * rows g.ℓ * vocab g.ℓ := by
  have := h.batch
  have hb := h.bytes_bound
  have he := Nat.mul_le_mul_right (vocab g.ℓ) hr
  rw [Nat.succ_mul] at he
  rw [Nat.mul_assoc] at hb
  rw [Nat.mul_comm (vocab g.ℓ) r, Nat.mul_assoc 4 (rows g.ℓ)]
  omega

theorem state_bounds {a u : Nat} (ha : a < groups g.ℓ) (hu : u < 3104) :
    3104 * a + u < 2 ^ 20 := by
  have := h.groups_bounds
  omega

end Call

/-! ## A pass over a block's words

Divide the offset first by the vector width and then by the block
size. The remainders determine the word within the vector and lane,
the quotient determines the visit. -/

section
variable {w L t t' n n' b b' : Nat}

theorem cursor_inj (hw : w = 1 ∨ w = 4) (ht : t < 1024) (ht' : t' < 1024)
    (hb : b < w) (hb' : b' < w) (e : cursor w t n + b = cursor w t' n' + b') :
    t = t' ∧ n = n' ∧ b = b' := by
  unfold cursor at e
  rcases hw with rfl | rfl <;> omega

theorem cursor_cover (hw : w = 1 ∨ w = 4) (hL : 38388 ≤ L) {x : Nat} (hx : x < L) :
    (x / w) % 1024 < 1024 ∧ x / (1024*w) < visits w L ((x / w) % 1024) ∧
    x % w < w ∧ cursor w ((x / w) % 1024) (x / (1024*w)) + x % w = x := by
  unfold visits cursor
  rcases hw with rfl | rfl <;> omega

theorem cursor_lt (hw : w = 1 ∨ w = 4) (hL : 38388 ≤ L) (ht : t < 1024) :
    cursor w t n < L ↔ n < visits w L t := by
  unfold visits cursor
  rcases hw with rfl | rfl <;> omega

theorem cursor_fits (hw : w = 1 ∨ w = 4) (hal : L % 4 = 0) (hn : n < visits w L t)
    (hL : 38388 ≤ L) (ht : t < 1024) : cursor w t n + w ≤ L := by
  have hc := (cursor_lt hw hL ht).2 hn
  unfold cursor at *
  rcases hw with rfl | rfl <;> omega

theorem cursor_next : cursor w t (n + 1) = cursor w t n + 1024 * w := by
  unfold cursor
  rw [Nat.mul_succ, Nat.add_assoc]

theorem cursor_pair : cursor w t (n + 2) = cursor w t n + 2048 * w := by
  rw [cursor_next, cursor_next, Nat.add_assoc, ← Nat.add_mul]

theorem visits_vector (hL : 38388 ≤ L ∧ L ≤ 57588) (ht : t < 1024) :
    9 ≤ visits 4 L t ∧ visits 4 L t ≤ 15 := by
  unfold visits
  omega

theorem visits_scalar (hL : 38388 ≤ L ∧ L ≤ 57588) (ht : t < 1024) :
    37 ≤ visits 1 L t ∧ visits 1 L t ≤ 57 := by
  unfold visits
  omega

end

/-! ## The PTX tests for tails and odd counts -/

private theorem and_single (x i : Nat) : x &&& 2 ^ i = 0 ↔ x / 2 ^ i % 2 = 0 := by
  rw [Nat.ext_div_mod_iff (2 ^ i) (x &&& 2 ^ i) 0, Nat.and_div_two_pow, Nat.and_mod_two_pow,
    Nat.div_self (Nat.two_pow_pos _), Nat.and_one_is_mod, Nat.mod_self, Nat.and_zero,
    Nat.zero_div, Nat.zero_mod]; simp

/-- K63. The truncation to whole vectors changes nothing. -/
theorem span_mask {L : Nat} (hal : L % 4 = 0) (hl : L ≤ 57588) :
    L &&& 4294967292 = L := by
  apply Nat.ext_div_mod (n := 2 ^ 2)
  · rw [Nat.and_div_two_pow, show (4294967292 : Nat) / 2 ^ 2 = 2 ^ 30 - 1 from rfl,
        Nat.and_two_pow_sub_one_of_lt_two_pow (by omega)]
  · rw [Nat.and_mod_two_pow, show (4294967292 : Nat) % 2 ^ 2 = 0 from rfl, Nat.and_zero]
    exact hal.symm

/-- K77, K82 and K476. The mask applied to one less than the
remaining length determines whether there is an initial singleton. -/
theorem singleton_test {w : Nat} (hw : w = 1 ∨ w = 4) (L t : Nat) :
    (L - 1 - w * t) &&& (1024 * w) = 0 ↔ visits w L t % 2 = 1 := by
  unfold visits
  rcases hw with rfl | rfl
  · rw [show (1024 : Nat) * 1 = 2 ^ 10 from rfl, and_single]; omega
  · rw [show (1024 : Nat) * 4 = 2 ^ 12 from rfl, and_single]; omega

/-- K753–754. The scalar count loop processes pairs up to twice the
number of full pairs. -/
theorem count_mask {N : Nat} (hN : N ≤ 57) : N &&& 8388606 = 2 * (N / 2) := by
  apply Nat.ext_div_mod (n := 2 ^ 1)
  · rw [Nat.and_div_two_pow, show (8388606 : Nat) / 2 ^ 1 = 2 ^ 22 - 1 from rfl,
        Nat.and_two_pow_sub_one_of_lt_two_pow (by omega)]
    omega
  · rw [Nat.and_mod_two_pow, show (8388606 : Nat) % 2 ^ 1 = 0 from rfl, Nat.and_zero]
    omega

/-! ## Composing the partitions -/

namespace Call
variable {state j : Nat} {g : Launched} (h : Call state j g)
include h

theorem visit_cover {w x : Nat} (hw : w = 1 ∨ w = 4) (hx : x < vocab g.ℓ) :
    ∃ c < 3, ∃ t < 1024, ∃ n < visits w (span g.ℓ c) t, ∃ b < w,
      c * chunk g.ℓ + cursor w t n + b = x := by
  obtain ⟨hc, hy, eq⟩ := h.column_cover hx
  obtain ⟨ht, hn, hb, he⟩ := cursor_cover hw (h.span_bounds hc).1 hy
  exact ⟨_, hc, _, ht, _, hn, _, hb, by rw [Nat.add_assoc, he, eq]⟩

theorem visit_fits {w c t n : Nat} (hw : w = 1 ∨ w = 4) (hc : c < 3)
    (ht : t < 1024) (hn : n < visits w (span g.ℓ c) t) :
    cursor w t n + w ≤ span g.ℓ c ∧ c * chunk g.ℓ + cursor w t n + w ≤ vocab g.ℓ := by
  obtain ⟨hl, _, hal⟩ := h.span_bounds hc
  have hfit := cursor_fits hw hal hn hl ht
  have hend := h.span_end hc
  exact ⟨hfit, by omega⟩

theorem visit_inj {w c d t u n m b e : Nat} (hw : w = 1 ∨ w = 4) (hc : c < 3) (hd : d < 3)
    (ht : t < 1024) (hu : u < 1024) (hn : n < visits w (span g.ℓ c) t)
    (hm : m < visits w (span g.ℓ d) u) (hb : b < w) (he : e < w)
    (eq : c * chunk g.ℓ + cursor w t n + b = d * chunk g.ℓ + cursor w u m + e) :
    c = d ∧ t = u ∧ n = m ∧ b = e := by
  have hn' := (h.visit_fits hw hc ht hn).1
  have hm' := (h.visit_fits hw hd hu hm).1
  rw [Nat.add_assoc, Nat.add_assoc (d * _)] at eq
  obtain ⟨hcd, hcurs⟩ := column_inj (ℓ := g.ℓ) (by omega) (by omega) eq
  exact ⟨hcd, cursor_inj hw ht hu hb he hcurs⟩

/-- The same bounds for key staging and for input and output vectors.
Offsets are bytes from the dynamic shared or global base. -/
theorem vector_bounds {r c t n : Nat} (hr : r < rows g.ℓ) (hc : c < 3)
    (ht : t < 1024) (hn : n < visits 4 (span g.ℓ c) t) :
    let i := cursor 4 t n
    let x := r * vocab g.ℓ + c * chunk g.ℓ + i
    (2080 + 4 * i) % 16 = 0 ∧ 2080 + 4 * i + 16 ≤ g.ℓ.dyn ∧
    4 * x % 16 = 0 ∧ 4 * x + 16 ≤ 4 * rows g.ℓ * vocab g.ℓ ∧ 4 * x < 2 ^ 32 := by
  obtain ⟨hs, hg⟩ := h.visit_fits (.inr rfl) hc ht hn
  have hl := span_le g.ℓ c
  have hd := h.shared
  have hrm := Nat.mul_le_mul_right (vocab g.ℓ) hr
  rw [Nat.succ_mul] at hrm
  have h1 : r * vocab g.ℓ % 4 = 0 := by rw [Nat.mul_mod, h.width.1, Nat.mul_zero]
  have h2 : c * chunk g.ℓ % 4 = 0 := by rw [Nat.mul_mod, h.chunk_bounds.2.2.1, Nat.mul_zero]
  have h3 : cursor 4 t n % 4 = 0 := by unfold cursor; omega
  have hb := h.bytes_bound
  rw [Nat.mul_assoc 4] at hb ⊢
  omega

end Call
end Lachesis.TopkMask
