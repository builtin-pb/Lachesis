import Kernels.TopK.Results
import Kernels.TopK.Engine
import Proofs.Kit.Input

/-! # Where the launch's bytes are, and what they hold at first -/

namespace Lachesis.TopK
open Front

variable {k : KLaunch} {d : KDecoded}

/-- The host's byte at address `a`. -/
def gb (k : KLaunch) (a : Nat) : Loc := (k.allocLoc 1 a).getD (.bar 0 0)

theorem alloc_in {A : Front.Alloc} (hA : A ∈ k.allocs) {a al : Nat} (h1 : A.base ≤ a) (h2 : a < A.base + A.size) (h3 : a % al = 0) : ∃ l, k.allocLoc al a = some l := by
  unfold KLaunch.allocLoc
  rw [ite_eq_left h3]
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hA
  cases hf : k.allocs.zipIdx.findSome? fun (A, k) => if A.base ≤ a ∧ a < A.base + A.size then some (Loc.heap k (a - A.base)) else none with
  | some l => exact ⟨l, rfl⟩
  | none =>
    have := List.findSome?_eq_none_iff.1 hf (A, i) (List.mk_mem_zipIdx_iff_getElem?.2 hi)
    simp [h1, h2] at this

namespace Setup
variable (h : Setup k d) (t : Thread k)
include h

theorem gb_in {p n a : Nat} (hb : k.Buffer p n) (h1 : p ≤ a) (h2 : a < p + n) : k.allocLoc 1 a = some (gb k a) := by
  obtain ⟨A, hA, h3, h4⟩ := hb
  obtain ⟨l, hl⟩ := alloc_in (al := 1) hA (h3.trans h1) (by omega) (Nat.mod_one _)
  rw [gb, hl]; rfl

omit t in
theorem gb_inj {p n q m a b : Nat} (h1 : k.Buffer p n) (h2 : k.Buffer q m) (ha : p ≤ a ∧ a < p + n) (hb : q ≤ b ∧ b < q + m) (he : gb k a = gb k b) : a = b :=
  KLaunch.allocLoc_inj (h.gb_in h1 ha.1 ha.2) (he ▸ h.gb_in h2 hb.1 hb.2)

/-- `m` words of `w` bytes each in a buffer. -/
theorem elems_gl {p n w m a : Nat} (hb : k.Buffer p n) (h1 : p ≤ a) (h2 : a + w * m ≤ p + n) (h3 : a % (w * m) = 0) (h4 : 0 < w * m) :
    (env k d t).elems (.sp .global) w m a = some ((List.range m).map fun i => (List.range w).map fun j => gb k (a + i * w + j)) := by
  have hg : ((env k d t).locate (.sp .global) (w * m) a).isSome = true := by
    rw [h.locate_gl]
    obtain ⟨A, hA, h5, h6⟩ := hb
    obtain ⟨l, hl⟩ := alloc_in (al := w * m) hA (h5.trans h1) (by omega) h3
    rw [hl]; rfl
  have each : ∀ i ∈ List.range m, (List.range w).mapM (fun j => (env k d t).locate (.sp .global) 1 (a + i * w + j)) = some ((List.range w).map fun j => gb k (a + i * w + j)) := fun i hi => by
    refine mapM_some fun j hj => ?_
    have hi := List.mem_range.1 hi; have hj := List.mem_range.1 hj
    have : (i + 1) * w ≤ m * w := Nat.mul_le_mul_right _ hi
    rw [h.locate_gl]
    exact h.gb_in hb (by omega) (by rw [Nat.succ_mul, Nat.mul_comm m] at this; omega)
  simp only [Env.elems, hg, guard, ↓reduceIte, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
  exact mapM_some each
end Setup

theorem range_four : List.range 4 = [0, 1, 2, 3] := rfl
theorem digits_four (a b c d : Nat) : a * 256 ^ 0 + (b * 256 ^ 1 + (c * 256 ^ 2 + (d * 256 ^ 3 + 0))) = a + 256 * (b + 256 * (c + 256 * d)) := by
  simp only [pow_succ, pow_zero]; omega
theorem digits_sum (g : Nat → Nat) : ((List.range 4).map fun j => g j * 256 ^ j).sum = g 0 + 256 * (g 1 + 256 * (g 2 + 256 * g 3)) := by
  rw [range_four, List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_nil, List.sum_cons, List.sum_cons, List.sum_cons, List.sum_cons, List.sum_nil]
  exact digits_four _ _ _ _
theorem digits (a b c d : Nat) (h0 : a < 256) (h1 : b < 256) (h2 : c < 256) (h3 : d < 256) :
    (a + 256 * (b + 256 * (c + 256 * d))) / 256 ^ 0 % 256 = a ∧ (a + 256 * (b + 256 * (c + 256 * d))) / 256 ^ 1 % 256 = b ∧ (a + 256 * (b + 256 * (c + 256 * d))) / 256 ^ 2 % 256 = c ∧ (a + 256 * (b + 256 * (c + 256 * d))) / 256 ^ 3 % 256 = d ∧
      a + 256 * (b + 256 * (c + 256 * d)) < 2 ^ 32 := by
  have e (x y : Nat) (hx : x < 256) : (x + 256 * y) / 256 = y ∧ (x + 256 * y) % 256 = x := by omega
  obtain ⟨a1, a2⟩ := e a (b + 256 * (c + 256 * d)) h0
  obtain ⟨b1, b2⟩ := e b (c + 256 * d) h1
  obtain ⟨c1, c2⟩ := e c d h2
  refine ⟨by rw [Nat.pow_zero, Nat.div_one, a2], by rw [Nat.pow_one, a1, b2], by rw [Nat.pow_succ, Nat.pow_one, ← Nat.div_div_eq_div_mul, a1, b1, c2], ?_, by omega⟩
  rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, a1, b1, c1, Nat.mod_eq_of_lt h3]


/-! ## Shared memory -/

/-- Byte `o` of block `c`'s dynamic shared memory. -/
def sr (c o : Nat) : Loc := .byte srVar.name (some (c, none)) o

theorem win_div (t : Thread k) {a : Nat} (ha : a < W24) : (win k t + a) / W24 = rk k t.1 ∧ (win k t + a) % W24 = a := by
  unfold win
  constructor
  · rw [Nat.mul_comm, Nat.mul_add_div (by decide), Nat.div_eq_of_lt ha, Nat.add_zero]
  · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ha]

namespace Setup
variable (h : Setup k d) (t : Thread k)
include h

/-- `m` words of `w` bytes each in the dynamic shared memory. -/
theorem elems_sr {w m a o : Nat} (ha : a = win k t + (1280 + o)) (h2 : o + w * m ≤ 156416) (h3 : 128 % (w * m) = 0) (h4 : o % (w * m) = 0) (h5 : 0 < w * m) :
    (env k d t).elems (.sp .shared) w m a = some ((List.range m).map fun i => (List.range w).map fun j => sr t.1 (o + i * w + j)) := by
  subst ha
  have loc {al o' : Nat} (h6 : o' < 156416) (h7 : 128 % al = 0) (h8 : o' % al = 0) : (env k d t).locate (.sp .shared) al (win k t + (1280 + o')) = some (sr t.1 o') := by
    have hW : 1280 + o' < W24 := by have : (156416 : Nat) + 1280 < W24 := by decide
                                    omega
    obtain ⟨g1, g2⟩ := win_div t hW
    rw [h.locate_sh, g1, g2, ite_eq_left rfl, shLoc_sr h6 h7 h8]; rfl
  have hg : ((env k d t).locate (.sp .shared) (w * m) (win k t + (1280 + o))).isSome = true := by rw [loc (by omega) h3 h4]; rfl
  have each : ∀ i ∈ List.range m, (List.range w).mapM (fun j => (env k d t).locate (.sp .shared) 1 (win k t + (1280 + o) + i * w + j)) = some ((List.range w).map fun j => sr t.1 (o + i * w + j)) := fun i hi => by
    refine mapM_some fun j hj => ?_
    have hi := List.mem_range.1 hi; have hj := List.mem_range.1 hj
    have : (i + 1) * w ≤ m * w := Nat.mul_le_mul_right _ hi
    rw [show win k t + (1280 + o) + i * w + j = win k t + (1280 + (o + i * w + j)) by omega]
    exact loc (by rw [Nat.succ_mul, Nat.mul_comm m] at this; omega) (Nat.mod_one _) (Nat.mod_one _)
  simp only [Env.elems, hg, guard, ↓reduceIte, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
  exact mapM_some each

theorem bytes_sr {q a o al : Nat} (ha : a = win k t + (1280 + o)) (h2 : o + q ≤ 156416) (h3 : 128 % al = 0) (h4 : o % al = 0) (h5 : 0 < q) :
    (env k d t).bytes (.sp .shared) al q a = some ((List.range q).map fun j => sr t.1 (o + j)) := by
  subst ha
  have loc {al o' : Nat} (h6 : o' < 156416) (h7 : 128 % al = 0) (h8 : o' % al = 0) : (env k d t).locate (.sp .shared) al (win k t + (1280 + o')) = some (sr t.1 o') := by
    have hW : 1280 + o' < W24 := by have : (156416 : Nat) + 1280 < W24 := by decide
                                    omega
    obtain ⟨g1, g2⟩ := win_div t hW
    rw [h.locate_sh, g1, g2, ite_eq_left rfl, shLoc_sr h6 h7 h8]; rfl
  have hg : ((env k d t).locate (.sp .shared) al (win k t + (1280 + o))).isSome = true := by rw [loc (by omega) h3 h4]; rfl
  simp only [Env.bytes, hg, guard, ↓reduceIte, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
  refine mapM_some fun j hj => ?_
  have hj := List.mem_range.1 hj
  rw [show win k t + (1280 + o) + j = win k t + (1280 + (o + j)) by omega]
  exact loc (by omega) (Nat.mod_one _) (Nat.mod_one _)

/-! ## What the host wrote -/

omit t in
theorem word_holds {q : Nat} (hw : k.Written q 4) : k.Holds q 4 (k.word q) ∧ k.word q < 2 ^ 32 := by
  obtain ⟨A, hA, h1, h2, hs⟩ := hw
  obtain ⟨B, hB⟩ : ∃ B, k.allocs.find? (fun A => A.base ≤ q ∧ q + 4 ≤ A.base + A.size) = some B :=
    Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨A, hA, by simp [h1, h2]⟩)
  have hBr := List.find?_some hB
  simp only [decide_eq_true_eq] at hBr
  obtain ⟨a, ha⟩ := List.mem_iff_getElem?.1 hA
  obtain ⟨b, hb⟩ := List.mem_iff_getElem?.1 (List.mem_of_find?_eq_some hB)
  obtain rfl : b = a := by
    by_contra hne
    rcases h.admits.apart b a B A hb ha hne with h | h <;> omega
  rw [hb] at ha; cases ha
  choose! f hf using fun j hj => Option.isSome_iff_exists.1 (hs j hj)
  have e : k.word q = (f 0).val + 256 * ((f 1).val + 256 * ((f 2).val + 256 * (f 3).val)) := by
    unfold KLaunch.word
    rw [hB, Option.map_some, Option.getD_some]
    exact (congrArg List.sum (List.map_congr_left fun j hj => by rw [hf j (List.mem_range.1 hj), Option.map_some, Option.getD_some])).trans (digits_sum fun j => (f j).val)
  obtain ⟨d0, d1, d2, d3, d4⟩ := digits _ _ _ _ (f 0).isLt (f 1).isLt (f 2).isLt (f 3).isLt
  rw [← e] at d0 d1 d2 d3 d4
  refine ⟨⟨_, hA, h1, h2, fun j hj => ?_⟩, d4⟩
  rw [hf j hj, Option.map_some]
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · rw [d0]
  · rw [d1]
  · rw [d2]
  · rw [d3]

end Setup

/-- The bytes that the launch is given: the lengths, and each row's scores up to the next row's. Those past a row's length may be ones that nobody wrote. -/
def Given (k : KLaunch) (l : Loc) : Prop := ∃ a, (Arr.lengths.addr k ≤ a ∧ a < Arr.lengths.addr k + rows k * 4 ∨ ∃ r < rows k, Arr.scores.addr k + r * (2 * stride k) ≤ a ∧ a < Arr.scores.addr k + r * (2 * stride k) + 2 * stride k) ∧ l = gb k a

/-- A byte of row `i`'s output or workspace. -/
def Mine (k : KLaunch) (i : Nat) (l : Loc) : Prop := ∃ a, (Arr.output.addr k + i * 8192 ≤ a ∧ a < Arr.output.addr k + i * 8192 + 8192 ∨ Arr.workspace.addr k + i * 16384 ≤ a ∧ a < Arr.workspace.addr k + i * 16384 + 16384) ∧ i < rows k ∧ l = gb k a

open Classical in
/-- What is known of the memory at first. -/
noncomputable def mem0 (k : KLaunch) (d : KDecoded) : Mem := fun l =>
  if IsB l then if Given k l then match k.init d l with | .num b => .num b | _ => .any else .any else .obj

section
variable (h : Setup k d)
include h

theorem len_le {r : Nat} (hr : r < rows k) : len k r ≤ stride k ∧ len k r ≤ 2 ^ 19 ∧ k.Written (Arr.scores.addr k + r * (2 * stride k)) (2 * len k r) := by
  unfold len
  split
  · rename_i hl; exact h.host.scores r hr hl
  · obtain ⟨A, hA, h1, h2⟩ := (h.host.arrays .scores).2
    have : r * (2 * stride k) ≤ rows k * (2 * stride k) := Nat.mul_le_mul_right _ hr.le
    exact ⟨Nat.zero_le _, Nat.zero_le _, A, hA, by omega, by change _ ≤ _; simp only [Arr.size] at h2; omega, by omega⟩

/-- A given byte lies in an array of the host's. -/
theorem given_in {a : Nat} (ha : Arr.lengths.addr k ≤ a ∧ a < Arr.lengths.addr k + rows k * 4 ∨ ∃ r < rows k, Arr.scores.addr k + r * (2 * stride k) ≤ a ∧ a < Arr.scores.addr k + r * (2 * stride k) + 2 * stride k) :
    ∃ x : Arr, (x = .lengths ∨ x = .scores) ∧ x.addr k ≤ a ∧ a < x.addr k + x.size k ∧ k.allocLoc 1 a = some (gb k a) := by
  rcases ha with ha | ⟨r, hr, ha⟩
  · have h5 : a < Arr.lengths.addr k + Arr.lengths.size k := by simpa only [Arr.size] using ha.2
    exact ⟨.lengths, .inl rfl, ha.1, h5, h.gb_in (h.host.arrays .lengths).2 ha.1 h5⟩
  · have h4 : (r + 1) * (2 * stride k) ≤ rows k * (2 * stride k) := Nat.mul_le_mul_right _ hr
    rw [Nat.succ_mul] at h4
    have h5 : a < Arr.scores.addr k + Arr.scores.size k := by simp only [Arr.size]; omega
    exact ⟨.scores, .inr rfl, by omega, h5, h.gb_in (h.host.arrays .scores).2 (by omega) h5⟩

theorem given_heap {l : Loc} (hl : Given k l) : ∃ i o, l = .heap i o := by
  obtain ⟨a, ha, rfl⟩ := hl
  obtain ⟨_, _, _, _, hg⟩ := given_in h ha
  obtain ⟨_, _, _, _, e⟩ := KLaunch.allocLoc_heap hg
  exact ⟨_, _, e⟩

theorem given_isB {l : Loc} (hl : Given k l) : IsB l := by obtain ⟨_, _, rfl⟩ := given_heap h hl; trivial

/-- A byte of a score that counts. -/
theorem score_num {r a : Nat} (hr : r < rows k) (h1 : Arr.scores.addr k + r * (2 * stride k) ≤ a) (h2 : a < Arr.scores.addr k + r * (2 * stride k) + 2 * len k r) : Given k (gb k a) ∧ ∃ b < 256, mem0 k d (gb k a) = .num b := by
  obtain ⟨h3, -, hw⟩ := len_le h hr
  have hg : Given k (gb k a) := ⟨a, .inr ⟨r, hr, h1, by omega⟩, rfl⟩
  obtain ⟨v, hv⟩ := Lachesis.KLaunch.Written.holds hw h1 (k := 1) (by omega)
  have := Lachesis.KLaunch.Holds.init h.admits hv (j := 0) (by decide) (h.gb_in (Lachesis.KLaunch.Written.buffer hw) h1 h2)
  exact ⟨hg, _, Nat.mod_lt _ (by decide), by simp only [mem0, given_isB h hg, hg, ↓reduceIte]; rw [show k.init d (gb k a) = _ from this]⟩

theorem mem0_flat (l : Loc) : mem0 k d l = .obj ∨ IsB l ∧ (mem0 k d l = .any ∨ ∃ b < 256, mem0 k d l = .num b ∧ (k.prog d).init l = .num b) := by
  unfold mem0
  split
  · rename_i hB
    right; refine ⟨hB, ?_⟩
    split
    · rename_i hg
      obtain ⟨i, o, rfl⟩ := given_heap h hg
      change (match k.init d (.heap i o) with | .num b => Cell.num b | _ => Cell.any) = _ ∨ ∃ b < 256, (match k.init d (.heap i o) with | .num b => Cell.num b | _ => Cell.any) = _ ∧ k.init d (.heap i o) = _
      simp only [KLaunch.init, Loc.init]
      cases (k.allocs[i]?).bind (·.init o) with
      | none => exact .inl rfl
      | some b => exact .inr ⟨b.val, b.isLt, rfl, rfl⟩
    · exact .inl rfl
  · exact .inl rfl

/-- A given byte holds a number, or what nobody wrote. -/
theorem mem0_plain {l : Loc} (hl : Given k l) : (mem0 k d l).plain := by
  rcases mem0_flat h l with h1 | ⟨-, h1 | ⟨b, -, h1, -⟩⟩
  · simp only [mem0, given_isB h hl, hl, ↓reduceIte] at h1
    split at h1 <;> cases h1
  · rw [h1]; trivial
  · rw [h1]; trivial

/-- A word of four written bytes. -/
theorem mem0_word {a v w : Nat} (hh : k.Holds a w v) (hv : v < 256 ^ w) (hg : ∀ j < w, Given k (gb k (a + j))) : (mem0 k d).word [] ((List.range w).map fun j => gb k (a + j)) = some v := by
  have each : ((List.range w).map fun j => gb k (a + j)).mapM (fun l => (mem0 k d l).get []) = some ((List.range w).map fun j => v / 256 ^ j % 256) := by
    rw [List.mapM_map]
    refine mapM_some fun j hj => ?_
    have hj := List.mem_range.1 hj
    have hl := hg j hj
    have hB := given_isB h hl
    obtain ⟨A, hA, h1, h2, h3⟩ := id hh
    have := Lachesis.KLaunch.Holds.init h.admits hh hj (h.gb_in (p := a) (n := w) ⟨A, hA, h1, h2⟩ (by omega) (by omega))
    simp only [Function.comp, mem0, hB, hl, ↓reduceIte, this, Cell.get]
  unfold Mem.word
  rw [each, Option.map_some]
  congr 1
  exact foldr_bytes (by simpa using hv) fun i b hb => by
    rw [List.getElem?_map] at hb
    obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 hb
    obtain ⟨hlt, hj⟩ := List.getElem?_eq_some_iff.1 hj
    simp at hj; subst hj; rfl

/-- A row's length, as the launch gives it. -/
theorem mem0_length {r : Nat} (hr : r < rows k) : (mem0 k d).word [] ((List.range 4).map fun j => gb k (Arr.lengths.addr k + 4 * r + j)) = some (length k r) ∧ length k r < 2 ^ 32 := by
  obtain ⟨A, hA, h1, h2, h3⟩ := h.host.lengths
  simp only [Arr.size] at h2 h3
  have hw : k.Written (Arr.lengths.addr k + 4 * r) 4 := ⟨A, hA, by omega, by omega, fun j hj => by
    have := h3 (4 * r + j) (by omega)
    rwa [show Arr.lengths.addr k - A.base + (4 * r + j) = Arr.lengths.addr k + 4 * r - A.base + j by omega] at this⟩
  obtain ⟨h4, h5⟩ := h.word_holds hw
  exact ⟨mem0_word h h4 (by simpa [length] using h5) fun j hj => ⟨_, .inl ⟨by omega, by omega⟩, rfl⟩, h5⟩
end

section
variable (h : Setup k d)
include h

theorem buf_out {i : Nat} (hi : i < rows k) : k.Buffer (Arr.output.addr k + i * 8192) 8192 := by
  obtain ⟨-, A, hA, h1, h2⟩ := h.host.arrays .output
  simp only [Arr.size] at h2
  have : (i + 1) * 8192 ≤ rows k * 8192 := Nat.mul_le_mul_right _ hi
  exact ⟨A, hA, by omega, by omega⟩
theorem buf_work {i : Nat} (hi : i < rows k) : k.Buffer (Arr.workspace.addr k + i * 16384) 16384 := by
  obtain ⟨-, A, hA, h1, h2⟩ := h.host.arrays .workspace
  simp only [Arr.size] at h2
  have : (i + 1) * 16384 ≤ rows k * 16384 := Nat.mul_le_mul_right _ hi
  exact ⟨A, hA, by omega, by omega⟩

/-- A row's bytes, by their addresses: in an array that is not given. -/
theorem mine_at {i : Nat} {l : Loc} (hl : Mine k i l) : ∃ (x : Arr) (a : Nat), (x = .output ∨ x = .workspace) ∧ x.addr k ≤ a ∧ a < x.addr k + x.size k ∧ l = gb k a ∧ k.allocLoc 1 a = some l := by
  obtain ⟨a, ha, hi, rfl⟩ := hl
  have h1 : (i + 1) * 8192 ≤ rows k * 8192 := Nat.mul_le_mul_right _ hi
  have h2 : (i + 1) * 16384 ≤ rows k * 16384 := Nat.mul_le_mul_right _ hi
  rcases ha with ha | ha
  · exact ⟨.output, a, .inl rfl, by omega, by simp only [Arr.size]; omega, rfl, h.gb_in (buf_out h hi) (by omega) (by omega)⟩
  · exact ⟨.workspace, a, .inr rfl, by omega, by simp only [Arr.size]; omega, rfl, h.gb_in (buf_work h hi) (by omega) (by omega)⟩

theorem mine_heap {i : Nat} {l : Loc} (hl : Mine k i l) : ∃ i o, l = .heap i o := by
  obtain ⟨_, _, _, _, _, _, h1⟩ := mine_at h hl
  obtain ⟨_, _, _, _, e⟩ := KLaunch.allocLoc_heap h1
  exact ⟨_, _, e⟩

theorem given_at {l : Loc} (hl : Given k l) : ∃ (x : Arr) (a : Nat), (x = .lengths ∨ x = .scores) ∧ x.addr k ≤ a ∧ a < x.addr k + x.size k ∧ l = gb k a ∧ k.allocLoc 1 a = some l := by
  obtain ⟨a, ha, rfl⟩ := hl
  obtain ⟨x, h1, h2, h3, h4⟩ := given_in h ha
  exact ⟨x, a, h1, h2, h3, rfl, h4⟩

theorem given_mine {i : Nat} {l : Loc} (hl : Given k l) : ¬Mine k i l := fun hm => by
  obtain ⟨x, a, hx, h1, h2, -, h3⟩ := given_at h hl
  obtain ⟨y, b, hy, h4, h5, -, h6⟩ := mine_at h hm
  obtain rfl := KLaunch.allocLoc_inj h3 h6
  have := h.host.apart x y (by rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp)
  unfold Apart at this; omega

theorem mine_apart {i j : Nat} {l : Loc} (hij : i ≠ j) (hl : Mine k i l) : ¬Mine k j l := fun hm => by
  obtain ⟨a, ha, hi, rfl⟩ := hl
  obtain ⟨b, hb, hj, he⟩ := hm
  have h1 : (i + 1) * 8192 ≤ rows k * 8192 := Nat.mul_le_mul_right _ hi
  have h2 : (i + 1) * 16384 ≤ rows k * 16384 := Nat.mul_le_mul_right _ hi
  have h1' : (j + 1) * 8192 ≤ rows k * 8192 := Nat.mul_le_mul_right _ hj
  have h2' : (j + 1) * 16384 ≤ rows k * 16384 := Nat.mul_le_mul_right _ hj
  have hap := h.host.apart .output .workspace (by simp)
  simp only [Apart, Arr.size] at hap
  have key : a = b := by
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact h.gb_inj (a := a) (b := b) (buf_out h hi) (buf_out h hj) ha hb he
    · exact h.gb_inj (a := a) (b := b) (buf_out h hi) (buf_work h hj) ha hb he
    · exact h.gb_inj (a := a) (b := b) (buf_work h hi) (buf_out h hj) ha hb he
    · exact h.gb_inj (a := a) (b := b) (buf_work h hi) (buf_work h hj) ha hb he
  omega

/-- A row's bytes hold nothing known at first, but are bytes. -/
theorem mem0_mine {i : Nat} {l : Loc} (hl : Mine k i l) : mem0 k d l = .any := by
  have h1 : IsB l := by obtain ⟨_, _, rfl⟩ := mine_heap h hl; trivial
  have h2 : ¬Given k l := fun hg => given_mine h hg hl
  simp only [mem0, h1, h2, ↓reduceIte]
end
end Lachesis.TopK
