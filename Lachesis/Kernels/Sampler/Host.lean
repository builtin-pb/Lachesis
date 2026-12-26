import Kernels.Sampler.Bridge

/-! # What the launch gives a CTA to read -/
namespace Lachesis.Sampler
open text (program decoded)
open Front.KLaunch (arg)
open Front Exec
open Lockstep hiding arg
open Sampling

variable {ℓ : KLaunch}

/-- The `k` bytes from global address `a`. -/
def heap (ℓ : KLaunch) (a k : Nat) : List Loc := (List.range k).filterMap fun j => ℓ.allocLoc 1 (a + j)

theorem no_global (n : Nat) : program.V.vars.filter (·.space == .global) = [] ∧ (program.vars n).vars.filter (·.space == .global) = [] := by
  have h : (program.V.vars.filter (·.space == .global)).isEmpty = true := by by_reduction
  have h0 := List.isEmpty_iff.mp h
  refine ⟨h0, ?_⟩
  rw [KDecoded.vars, List.filter_map, List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro v hv
  have := List.filter_eq_nil_iff.mp h0 v hv
  simp only [Function.comp_apply]
  split <;> exact this

theorem locate_global {c t al a : Nat} (h : a % al = 0) : (ℓ.env program c t).locate (.sp .global) al a = ℓ.allocLoc 1 a := by
  change ℓ.locate program c t (.sp .global) al a = _
  simp only [KLaunch.locate, Vars.locateIn, Vars.locate, (no_global ℓ.dyn).2, List.findSome?_nil]
  simp [KLaunch.allocLoc, h, Nat.mod_one]

theorem sum_digits (f : Nat → Nat) (hf : ∀ i, f i < 256) : ∀ n, ((List.range n).map fun i => f i * 256 ^ i).sum < 256 ^ n ∧
    ∀ j < n, bits ((List.range n).map fun i => f i * 256 ^ i).sum (8 * j) 8 = f j := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    obtain ⟨lt, dig⟩ := ih
    have p : (256 : Nat) ^ n = 2 ^ (8 * n) := by rw [pow_mul]; norm_num
    refine ⟨by have := Nat.mul_le_mul_right (256 ^ n) (Nat.le_of_lt_succ (hf n)); rw [pow_succ]; omega, fun j hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
    · rw [← dig j h, p, bits, bits]
      have : 2 ^ (8 * n) = 2 ^ (8 * j) * (2 ^ 8 * 2 ^ (8 * (n - j - 1))) := by rw [← pow_add, ← pow_add]; congr 1; omega
      rw [this, show f n * (2 ^ (8 * j) * (2 ^ 8 * 2 ^ (8 * (n - j - 1)))) = 2 ^ (8 * j) * (2 ^ 8 * (f n * 2 ^ (8 * (n - j - 1)))) by ring,
        Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]
    · rw [bits, p, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (by rw [← p]; exact lt), Nat.zero_add]
      exact Nat.mod_eq_of_lt (hf j)

/-- The bytes of a written number, and that they hold it. -/
theorem read_number {a k : Nat} (h : ∀ j < k, byte ℓ program (a + j) ≠ .leftover) :
    (List.range k).mapM (fun j => ℓ.allocLoc 1 (a + j)) = some (heap ℓ a k) ∧
      Holds (ℓ.init program) (heap ℓ a k) (number ℓ program a k) := by
  have here : ∀ j < k, ∃ l b, ℓ.allocLoc 1 (a + j) = some l ∧ ℓ.init program l = .num b ∧ b < 256 := by
    intro j hj
    have := h j hj
    unfold byte at this
    cases hl : ℓ.allocLoc 1 (a + j) with
    | none => simp [hl] at this
    | some l =>
      rw [hl] at this
      obtain ⟨q, A, -, -, -, rfl⟩ := allocLoc_byte hl
      simp only [Option.map_some, Option.getD_some, KLaunch.init, Loc.init] at this
      cases hn : (ℓ.allocs[q]?).bind (·.init (a + j - A.base)) with
      | none => simp [hn] at this
      | some n => exact ⟨_, n.val, rfl, by simp [KLaunch.init, Loc.init, hn], n.isLt⟩
  have all : (List.range k).mapM (fun j => ℓ.allocLoc 1 (a + j)) = some (heap ℓ a k) := by
    obtain ⟨fp, hfp⟩ := mine_exists (a := a) (n := k) fun j hj => by obtain ⟨l, _, h, -⟩ := here j hj; rw [h]; rfl
    have : fp = heap ℓ a k := by
      unfold heap
      have gen : ∀ xs : List Nat, ∀ fp, xs.mapM (fun j => ℓ.allocLoc 1 (a + j)) = some fp →
          fp = xs.filterMap fun j => ℓ.allocLoc 1 (a + j) := by
        intro xs
        induction xs with
        | nil => intro fp h; simp at h; simp [h]
        | cons x xs ih =>
          intro fp h
          rw [List.mapM_cons] at h
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
          obtain ⟨l, h1, ys, h2, rfl⟩ := h
          rw [List.filterMap_cons, h1, ih _ h2]
      exact gen _ _ hfp
    rw [← this]; exact hfp
  refine ⟨all, ?_⟩
  have len : (heap ℓ a k).length = k := by simpa using (mapM_getElem? all).1
  obtain ⟨lt, dig⟩ := sum_digits (fun i => ((byte ℓ program (a + i)).part 8 0).getD 0) (fun i => by
    unfold Val.part; split <;> simp [bits]; omega) k
  refine ⟨by rw [len, pow_mul]; exact lt, fun j l hl => ?_⟩
  have hj : j < k := by rw [← len]; exact (List.getElem?_eq_some_iff.mp hl).1
  have dig := dig j hj
  change bits (number ℓ program a k) (8 * j) 8 = _ at dig
  rw [dig]
  obtain ⟨l', b, h1, h2, h3⟩ := here j hj
  have := (mapM_getElem? all).2 j
  rw [List.getElem?_range hj, Option.bind_some, h1, hl] at this
  cases this
  rw [h2, byte, h1]
  simp [h2, Val.part, bits, Nat.mod_eq_of_lt h3]

/-- **A read of global memory** the launch filled: each element's bytes, holding its number. -/
theorem read_global {c t a k m : Nat} (al : a % (k * m) = 0) (pos : 0 < k * m)
    (h : ∀ j < k * m, byte ℓ program (a + j) ≠ .leftover) :
    (ℓ.env program c t).elems (.sp .global) k m a = some ((List.range m).map fun i => heap ℓ (a + i * k) k) ∧
      ∀ i < m, Holds (ℓ.init program) (heap ℓ (a + i * k) k) (number ℓ program (a + i * k) k) := by
  have each : ∀ i < m, (List.range k).mapM (fun j => ℓ.allocLoc 1 (a + i * k + j)) = some (heap ℓ (a + i * k) k) ∧
      Holds (ℓ.init program) (heap ℓ (a + i * k) k) (number ℓ program (a + i * k) k) := fun i hi =>
    read_number fun j hj => by
      rw [Nat.add_assoc]
      refine h _ ?_
      calc i * k + j < i * k + k := by omega
        _ = (i + 1) * k := by ring
        _ ≤ m * k := Nat.mul_le_mul_right _ hi
        _ = k * m := Nat.mul_comm _ _
  refine ⟨?_, fun i hi => (each i hi).2⟩
  have first : ((ℓ.env program c t).locate (.sp .global) (k * m) a).isSome := by
    rw [locate_global al]
    have := h 0 pos
    rw [Nat.add_zero, byte] at this
    cases hl : ℓ.allocLoc 1 a with
    | none => rw [hl] at this; exact absurd rfl this
    | some l => rfl
  simp only [Env.elems, first, guard, Option.bind_eq_bind, ite_true, Option.pure_def, Option.bind_some]
  have : ∀ xs : List Nat, (∀ i ∈ xs, i < m) → xs.mapM (fun i => (List.range k).mapM fun j =>
      (ℓ.env program c t).locate (.sp .global) 1 (a + i * k + j)) = some (xs.map fun i => heap ℓ (a + i * k) k) := by
    intro xs
    induction xs with
    | nil => exact fun _ => rfl
    | cons x xs ih =>
      intro hx
      rw [List.mapM_cons, ih fun i hi => hx i (List.mem_cons_of_mem _ hi)]
      have := (each x (hx x List.mem_cons_self)).1
      simp only [locate_global (Nat.mod_one _), this]
      rfl
  exact this _ fun i hi => List.mem_range.mp hi

/-- A byte an output is decided from. -/
def Given (ℓ : KLaunch) (c : Nat) (l : Loc) : Prop := Among ℓ (sources ℓ program c) l

/-- A value an output is decided from, read as `m` elements of `k` bytes. -/
structure Reads (ℓ : KLaunch) (c a k m : Nat) (f : Nat → Nat) : Prop where
  elems : ∀ t, (ℓ.env program c t).elems (.sp .global) k m a = some ((List.range m).map fun i => heap ℓ (a + i * k) k)
  holds : ∀ i < m, Holds (ℓ.init program) (heap ℓ (a + i * k) k) (f i)
  given : ∀ i < m, ∀ l ∈ heap ℓ (a + i * k) k, Given ℓ c l

theorem Reads.of {c a k m : Nat} {x : Nat × Nat} (al : a % (k * m) = 0) (pos : 0 < k * m) (hx : x ∈ sources ℓ program c)
    (lo : x.1 ≤ a) (hi : a + k * m ≤ x.1 + x.2) (h : ∀ j < k * m, byte ℓ program (a + j) ≠ .leftover) :
    Reads ℓ c a k m fun i => number ℓ program (a + i * k) k := by
  refine ⟨fun t => (read_global al pos h).1, (read_global (c := 0) (t := 0) al pos h).2, fun i hi' l hl => ?_⟩
  obtain ⟨j, hj, hl⟩ := List.mem_filterMap.mp hl
  have : i * k + j < k * m := by
    have := List.mem_range.mp hj
    calc i * k + j < i * k + k := by omega
      _ = (i + 1) * k := by ring
      _ ≤ m * k := Nat.mul_le_mul_right _ hi'
      _ = k * m := Nat.mul_comm _ _
  exact ⟨x, hx, a + i * k + j - x.1, by omega, by rw [← hl]; congr 1; omega⟩

/-- What is read lies in the 64-bit addresses. -/
theorem Reads.lt {c a k m : Nat} {f : Nat → Nat} (R : Reads ℓ c a k m f) (adm : ℓ.Admits program) (hk : 0 < k) (hm : 0 < m) : a < 2 ^ 64 := by
  have h := R.elems 0
  simp only [Env.elems, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨-, -, h⟩ := h
  obtain ⟨len, at_⟩ := mapM_getElem? h
  have at_ := at_ 0
  rw [List.getElem?_range hm, List.getElem?_eq_getElem (by simpa [len] using hm), Option.bind_some] at at_
  obtain ⟨len, at_⟩ := mapM_getElem? at_
  have at_ := at_ 0
  rw [List.getElem?_range hk, List.getElem?_eq_getElem (by rw [len]; simpa using hk), Option.bind_some, locate_global (Nat.mod_one _)] at at_
  obtain ⟨q, A, hA, -, h, -⟩ := allocLoc_byte at_
  have := adm.below A (List.mem_of_getElem? hA)
  omega

/-- **What CTA `c` reads of global memory.** -/
structure Inputs (ℓ : KLaunch) (c : Nat) : Prop where
  /-- the vocabulary is a multiple of 4, and the row's place fits 64 bits -/
  four : V ℓ % 4 = 0
  small : V ℓ < 2 ^ 32
  place : ∀ j < V ℓ, probs ℓ + 4 * (V ℓ * row ℓ program c + j) + 4 ≤ 2 ^ 64
  rows : row ℓ program c < 2 ^ 32
  strides : arg ℓ 13 ≤ 1 ∧ arg ℓ 14 ≤ 1
  wide : offset ℓ program c < 2 ^ 64
  bounded : topK ℓ program c < 2 ^ 32
  probs4 : ∀ j < V ℓ, j % 4 = 0 → Reads ℓ c (probs ℓ + 4 * (V ℓ * row ℓ program c + j)) 4 4 fun i => prob ℓ program c (j + i)
  probs1 : ∀ j < V ℓ, Reads ℓ c (probs ℓ + 4 * (V ℓ * row ℓ program c + j)) 4 1 fun _ => prob ℓ program c j
  index : indices ℓ ≠ 0 → Reads ℓ c (indices ℓ + 4 * c) 4 1 fun _ => row ℓ program c
  topK : topKs ℓ ≠ 0 → Reads ℓ c (topKs ℓ + 4 * row ℓ program c) 4 1 fun _ => topK ℓ program c
  topP : topPs ℓ ≠ 0 → Reads ℓ c (topPs ℓ + 4 * row ℓ program c) 4 1 fun _ => topP ℓ program c
  seed : seeds ℓ ≠ 0 → Reads ℓ c (seeds ℓ + 8 * (arg ℓ 13 * c)) 8 1 fun _ => seed ℓ program c
  offset : offsets ℓ ≠ 0 → Reads ℓ c (offsets ℓ + 8 * (arg ℓ 14 * c)) 8 1 fun _ => offset ℓ program c

theorem number_lt (a n : Nat) : number ℓ program a n < 256 ^ n :=
  (sum_digits (fun i => ((byte ℓ program (a + i)).part 8 0).getD 0) (fun i => by
    unfold Val.part; split <;> simp [bits]; omega) n).1

/-- An argument fits its parameter. -/
theorem arg_lt (adm : ℓ.Admits program) (i z : Nat)
    (h : (program.params.map (·.size))[i]? = some z) : arg ℓ i < 256 ^ z := by
  have len := adm.args
  have fits := adm.sizes
  rw [List.getElem?_map, Option.map_eq_some_iff] at h
  obtain ⟨q, hq, rfl⟩ := h
  have lt : i < ℓ.args.length := len ▸ (List.getElem?_eq_some_iff.mp hq).1
  have ha := List.getElem?_eq_getElem lt
  rw [arg, List.getD_eq_getElem?_getD, ha]
  exact fits q _ (List.mem_iff_getElem?.mpr ⟨i, by rw [List.getElem?_zip_eq_some]; exact ⟨hq, ha⟩⟩)

theorem sizes : program.params.map (·.size) = [8, 8, 8, 8, 8, 8, 4, 4, 4, 8, 8, 8, 8, 4, 4] := by by_reduction

theorem inputs_of (hc : ℓ.Admits program ∧ Contract ℓ program) {c : Nat} (hb : c < B ℓ) : Inputs ℓ c := by
  obtain ⟨adm, rows, -, -, -, -, four, ⟨s1, s2⟩, hrow, inp, -⟩ := hc
  have r := hrow c hb
  have small : V ℓ < 2 ^ 32 := arg_lt adm 8 4 (by rw [sizes]; rfl)
  have room : V ℓ * row ℓ program c + V ℓ ≤ rows * V ℓ := by
    calc _ = (row ℓ program c + 1) * V ℓ := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ r
  have hp := inp _ (List.mem_cons_self : (probs ℓ, 16, 4 * rows * V ℓ) ∈ inputs ℓ rows)
  have opt {a al n} (h : (a, al, n) ∈ [(topKs ℓ, 4, 4 * rows), (topPs ℓ, 4, 4 * rows), (indices ℓ, 4, 4 * B ℓ),
      (seeds ℓ, 8, 8 * if arg ℓ 13 = 1 then B ℓ else 1), (offsets ℓ, 8, 8 * if arg ℓ 14 = 1 then B ℓ else 1)]) (h0 : a ≠ 0) :
      a % al = 0 ∧ ∀ j < n, byte ℓ program (a + j) ≠ .leftover :=
    inp (a, al, n) (List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨h, by simpa using h0⟩))
  have src {a i n} (h : (a, i, n) ∈ [(topKs ℓ, 4 * row ℓ program c, 4), (topPs ℓ, 4 * row ℓ program c, 4), (indices ℓ, 4 * c, 4),
      (seeds ℓ, 8 * (arg ℓ 13 * c), 8), (offsets ℓ, 8 * (arg ℓ 14 * c), 8)]) (h0 : a ≠ 0) : (a + i, n) ∈ sources ℓ program c :=
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(a, i, n), List.mem_filter.mpr ⟨h, by simpa using h0⟩, rfl⟩)
  -- one element at an offset of an optional tensor
  have one {a al n i k} (h1 : (a, al, n) ∈ [(topKs ℓ, 4, 4 * rows), (topPs ℓ, 4, 4 * rows), (indices ℓ, 4, 4 * B ℓ),
      (seeds ℓ, 8, 8 * if arg ℓ 13 = 1 then B ℓ else 1), (offsets ℓ, 8, 8 * if arg ℓ 14 = 1 then B ℓ else 1)])
      (h2 : (a, i, k) ∈ [(topKs ℓ, 4 * row ℓ program c, 4), (topPs ℓ, 4 * row ℓ program c, 4), (indices ℓ, 4 * c, 4),
      (seeds ℓ, 8 * (arg ℓ 13 * c), 8), (offsets ℓ, 8 * (arg ℓ 14 * c), 8)]) (h0 : a ≠ 0) (pos : 0 < k) (hal : al = k)
      (hi : i % k = 0) (fit : i + k ≤ n) : Reads ℓ c (a + i) k 1 fun _ => number ℓ program (a + i) k := by
    obtain ⟨g1, g2⟩ := opt h1 h0
    subst hal
    have := Reads.of (a := a + i) (k := al) (m := 1) (by rw [Nat.mul_one, Nat.add_mod, g1, hi]; simp) (by omega) (src h2 h0) le_rfl
      (by dsimp; omega) fun j hj => by rw [Nat.add_assoc]; exact g2 _ (by omega)
    refine ⟨this.elems, fun i' hi' => ?_, this.given⟩
    have h := this.holds i' hi'
    obtain rfl : i' = 0 := by omega
    simpa using h
  have stride {s} (h : s ≤ 1) : 8 * (s * c) + 8 ≤ 8 * if s = 1 then B ℓ else 1 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h | h <;> simp [h]; omega
  have row4 {j m} (hj : j + m ≤ V ℓ) (al : (4 * (V ℓ * row ℓ program c + j)) % (4 * m) = 0) (hm : m = 1 ∨ m = 4) :
      Reads ℓ c (probs ℓ + 4 * (V ℓ * row ℓ program c + j)) 4 m fun i => prob ℓ program c (j + i) := by
    have h16 : probs ℓ % 16 = 0 := hp.1
    have hx : (probs ℓ + 4 * (V ℓ * row ℓ program c), 4 * V ℓ) ∈ sources ℓ program c := List.mem_cons_self
    have := Reads.of (a := probs ℓ + 4 * (V ℓ * row ℓ program c + j)) (k := 4) (m := m)
      (by rcases hm with rfl | rfl <;> omega) (by omega) hx (by dsimp; omega) (by dsimp; omega) fun i hi => by
        rw [Nat.add_assoc]; refine hp.2 _ ?_
        change _ < 4 * rows * V ℓ
        rw [Nat.mul_assoc]; omega
    refine ⟨this.elems, fun i hi => ?_, this.given⟩
    have h := this.holds i hi
    unfold prob
    convert h using 2
    ring
  have v4 : V ℓ * row ℓ program c % 4 = 0 := by rw [Nat.mul_mod, four]; simp
  refine ⟨four, small, fun j hj => ?_, ?_, ⟨s1, s2⟩, ?_, ?_, fun j hj h4 => row4 (j := j) (m := 4) (by omega) (by omega) (.inr rfl),
    fun j hj => ?_,
    fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  rotate_left 4
  · have := row4 (j := j) (m := 1) (by omega) (by omega) (.inl rfl)
    exact ⟨this.elems, fun i hi => by obtain rfl : i = 0 := by omega
                                      exact this.holds 0 hi, this.given⟩
  rotate_right 4
  · have h := hp.2 (4 * (V ℓ * row ℓ program c + j) + 3) (by change _ < 4 * rows * V ℓ; rw [Nat.mul_assoc]; omega)
    unfold byte at h
    cases hl : ℓ.allocLoc 1 (probs ℓ + (4 * (V ℓ * row ℓ program c + j) + 3)) with
    | none => rw [hl] at h; exact absurd rfl h
    | some l =>
      obtain ⟨q, A, hA, -, h2, -⟩ := allocLoc_byte hl
      have := adm.below A (List.mem_of_getElem? hA)
      omega
  · unfold row
    split
    · have := adm.grid.1; unfold B at hb; omega
    · exact number_lt _ 4
  · unfold offset
    split
    · exact (arg_lt adm 12 8 (by rw [sizes]; rfl)).trans_eq (by norm_num)
    · exact (number_lt _ 8).trans_eq (by norm_num)
  · unfold topK
    split
    · exact (arg_lt adm 6 4 (by rw [sizes]; rfl)).trans_eq (by norm_num)
    · exact number_lt _ 4
  · have := one (i := 4 * c) (k := 4) (a := indices ℓ) (al := 4) (n := 4 * B ℓ) (by simp) (by simp) h (by omega) rfl (by omega) (by omega)
    unfold row; rw [ite_eq_right h]; exact this
  · have := one (i := 4 * row ℓ program c) (k := 4) (a := topKs ℓ) (al := 4) (n := 4 * rows) (by simp) (by simp) h (by omega) rfl (by omega) (by omega)
    unfold topK; rw [ite_eq_right h]; exact this
  · have := one (i := 4 * row ℓ program c) (k := 4) (a := topPs ℓ) (al := 4) (n := 4 * rows) (by simp) (by simp) h (by omega) rfl (by omega) (by omega)
    unfold topP; rw [ite_eq_right h]; exact this
  · have := one (i := 8 * (arg ℓ 13 * c)) (k := 8) (a := seeds ℓ) (al := 8) (n := 8 * if arg ℓ 13 = 1 then B ℓ else 1) (by simp) (by simp) h (by omega) rfl (by omega) (stride s1)
    unfold seed; rw [ite_eq_right h]; exact this
  · have := one (i := 8 * (arg ℓ 14 * c)) (k := 8) (a := offsets ℓ) (al := 8) (n := 8 * if arg ℓ 14 = 1 then B ℓ else 1) (by simp) (by simp) h (by omega) rfl (by omega) (stride s2)
    unfold offset; rw [ite_eq_right h]; exact this

end Lachesis.Sampler
