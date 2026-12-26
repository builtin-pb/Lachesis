import Kernels.Sampler.Algorithm
import Kernels.Sampler.Facts

/-! # The claim, from the machine

What each CTA's run on the lockstep machine must end in (`End`), and how the output ranges relate to its inputs. -/
namespace Lachesis.Sampler
open text (program decoded)
open Front.KLaunch (arg)
open Front Exec
open Lockstep hiding arg
open Sampling

variable {ℓ : KLaunch}

/-- The CTA's own output: the bytes `fp` of its token, or of its flag. -/
def Mine (ℓ : KLaunch) (a n : Nat) (fp : List Loc) : Prop := (List.range n).mapM (fun j => ℓ.allocLoc 1 (a + j)) = some fp

/-- **What a CTA's run ends in**: it read global memory only where its output is decided from, wrote only its own token and
flag, and these say an `s` that `Says` allows. -/
structure End (ℓ : KLaunch) (c : Fin ℓ.nctas) (Says : Option Nat → Prop) (C : Cfg ℓ.nthreads) : Prop where
  reads : ∀ u fp k, C.seen u fp k → (∀ n, k ≠ .write n) → ∀ l ∈ fp, program.V.spaceOf l = .global →
    Among ℓ (sources ℓ program c) l
  writes : ∀ u fp k, C.seen u fp k → k ≠ .read → ∀ l ∈ fp, program.V.spaceOf l = .global → ∃ v, k = .write v ∧
    (Mine ℓ (Sampling.tokens ℓ + 4 * c) 4 fp ∨ Mine ℓ (valid ℓ + c) 1 fp)
  sampled : V ℓ < 2 ^ 31 → ∃ s, Says s ∧
    ∀ fp, (Mine ℓ (Sampling.tokens ℓ + 4 * c) 4 fp → (∃ u, C.seen u fp (.write (s.getD 0))) ∧
        ∀ u v, C.seen u fp (.write v) → v = s.getD 0) ∧
      (Mine ℓ (valid ℓ + c) 1 fp → (∃ u, C.seen u fp (.write (if s.isSome then 1 else 0))) ∧
        ∀ u v, C.seen u fp (.write v) → v = if s.isSome then 1 else 0)

/-- Every CTA of the launch wins, in one number of ticks. -/
def Won (ℓ : KLaunch) (Says : Fin ℓ.nctas → Option Nat → Prop) : Prop := ∃ N, ∀ c, Wins program c (End ℓ c (Says c)) N (first program c)

theorem plain : Plain program := table.plain

/-- An address names one byte. -/
theorem allocLoc_inj {a b : Nat} {l : Loc} (ha : ℓ.allocLoc 1 a = some l) (hb : ℓ.allocLoc 1 b = some l) : a = b := by
  obtain ⟨k, A, hA, h1, h2, rfl⟩ := allocLoc_byte ha
  obtain ⟨k', B, hB, h3, h4, h⟩ := allocLoc_byte hb
  obtain ⟨rfl, h⟩ := Loc.heap.inj h
  rw [hA] at hB; cases hB
  omega

theorem allocLoc_global {a : Nat} {l : Loc} (ha : ℓ.allocLoc 1 a = some l) : program.V.spaceOf l = .global := by
  obtain ⟨_, _, _, _, _, rfl⟩ := allocLoc_byte ha; rfl

theorem Mine.get {a n : Nat} {fp : List Loc} (h : Mine ℓ a n fp) {l : Loc} (hl : l ∈ fp) : ∃ j < n, ℓ.allocLoc 1 (a + j) = some l := by
  obtain ⟨j, hj, h⟩ := mem_mapM h hl
  exact ⟨j, List.mem_range.mp hj, h⟩

theorem Mine.at_ {a n : Nat} {fp : List Loc} (h : Mine ℓ a n fp) {j : Nat} (hj : j < n) :
    ∃ l, ℓ.allocLoc 1 (a + j) = some l ∧ fp[j]? = some l := by
  have h' := (mapM_getElem? h).2 j
  rw [List.getElem?_range hj, Option.bind_some] at h'
  have : j < fp.length := by rw [(mapM_getElem? h).1]; simpa using hj
  exact ⟨fp[j], by rw [h', List.getElem?_eq_getElem this], List.getElem?_eq_getElem this⟩

theorem out_token : (Sampling.tokens ℓ, 4 * B ℓ) ∈ outputs ℓ := List.mem_cons_self
theorem out_valid : (valid ℓ, B ℓ) ∈ outputs ℓ := List.mem_cons_of_mem _ List.mem_cons_self

/-- An output is allocated, byte by byte. -/
theorem mine_exists {a n : Nat} (h : ∀ j < n, (ℓ.allocLoc 1 (a + j)).isSome) : ∃ fp, Mine ℓ a n fp := by
  unfold Mine
  have : ∀ xs : List Nat, (∀ j ∈ xs, (ℓ.allocLoc 1 (a + j)).isSome) → ∃ fp, xs.mapM (fun j => ℓ.allocLoc 1 (a + j)) = some fp := by
    intro xs
    induction xs with
    | nil => exact fun _ => ⟨[], rfl⟩
    | cons x xs ih =>
      intro h
      obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp (h x List.mem_cons_self)
      obtain ⟨fp, hf⟩ := ih fun j hj => h j (List.mem_cons_of_mem _ hj)
      exact ⟨l :: fp, by rw [List.mapM_cons, hl, hf]; rfl⟩
  exact this _ fun j hj => h j (List.mem_range.mp hj)

/-- What an output's address is beside another's, and beside what the output is decided from. -/
theorem apart_out (hc : ℓ.Admits program ∧ Contract ℓ program) {b b' : Nat} (hb : b < B ℓ) (hb' : b' < B ℓ) :
    (∀ i < 4, ∀ j < 4, Sampling.tokens ℓ + 4 * b + i = Sampling.tokens ℓ + 4 * b' + j → b = b') ∧
    (∀ i < 4, ∀ j < 1, Sampling.tokens ℓ + 4 * b + i ≠ valid ℓ + b' + j) ∧
    ∀ x ∈ sources ℓ program b, ∀ j < x.2, (∀ i < 4, x.1 + j ≠ Sampling.tokens ℓ + 4 * b' + i) ∧
      ∀ i < 1, x.1 + j ≠ valid ℓ + b' + i := by
  obtain ⟨-, rows, -, -, -, -, -, ⟨s1, s2⟩, hrow, -, -, -, ap, apin⟩ := hc
  refine ⟨fun i hi j hj h => by omega, fun i hi j hj h => by rcases ap with h' | h' <;> omega, ?_⟩
  -- each source lies in an input
  have inside : ∀ x ∈ sources ℓ program b, ∃ y ∈ inputs ℓ rows, y.1 ≤ x.1 ∧ x.1 + x.2 ≤ y.1 + y.2.2 := by
    have r := hrow b hb
    intro x hx
    simp only [sources, List.mem_cons, List.mem_map, List.mem_filter, List.not_mem_nil, or_false] at hx
    have opt {a al n} (h : (a, al, n) ∈ [(topKs ℓ, 4, 4 * rows), (topPs ℓ, 4, 4 * rows), (indices ℓ, 4, 4 * B ℓ),
        (seeds ℓ, 8, 8 * if arg ℓ 13 = 1 then B ℓ else 1), (offsets ℓ, 8, 8 * if arg ℓ 14 = 1 then B ℓ else 1)]) (h0 : a ≠ 0) :
        (a, al, n) ∈ inputs ℓ rows := List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨h, by simpa using h0⟩)
    rcases hx with rfl | ⟨⟨a, i, n⟩, ⟨h, h0⟩, rfl⟩
    · refine ⟨_, List.mem_cons_self, by simp, ?_⟩
      have : V ℓ * row ℓ program b + V ℓ ≤ rows * V ℓ := by
        calc _ = (row ℓ program b + 1) * V ℓ := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ r
      change probs ℓ + 4 * (V ℓ * row ℓ program b) + 4 * V ℓ ≤ probs ℓ + 4 * rows * V ℓ
      rw [Nat.mul_assoc]; omega
    · have h1 : a ≠ 0 := by simpa using h0
      clear h0
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨_, opt (a := topKs ℓ) (al := 4) (n := 4 * rows) (by simp) h1, Nat.le_add_right _ _, ?_⟩
        change topKs ℓ + 4 * row ℓ program b + 4 ≤ topKs ℓ + 4 * rows; omega
      · refine ⟨_, opt (a := topPs ℓ) (al := 4) (n := 4 * rows) (by simp) h1, Nat.le_add_right _ _, ?_⟩
        change topPs ℓ + 4 * row ℓ program b + 4 ≤ topPs ℓ + 4 * rows; omega
      · refine ⟨_, opt (a := indices ℓ) (al := 4) (n := 4 * B ℓ) (by simp) h1, Nat.le_add_right _ _, ?_⟩
        change indices ℓ + 4 * b + 4 ≤ indices ℓ + 4 * B ℓ; omega
      · refine ⟨_, opt (a := seeds ℓ) (al := 8) (n := 8 * if arg ℓ 13 = 1 then B ℓ else 1) (by simp) h1, Nat.le_add_right _ _, ?_⟩
        change seeds ℓ + 8 * (arg ℓ 13 * b) + 8 ≤ seeds ℓ + 8 * _
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp s1 with h | h <;> simp [h]; omega
      · refine ⟨_, opt (a := offsets ℓ) (al := 8) (n := 8 * if arg ℓ 14 = 1 then B ℓ else 1) (by simp) h1, Nat.le_add_right _ _, ?_⟩
        change offsets ℓ + 8 * (arg ℓ 14 * b) + 8 ≤ offsets ℓ + 8 * _
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp s2 with h | h <;> simp [h]; omega
  intro x hx j hj
  obtain ⟨y, hy, h1, h2⟩ := inside x hx
  have h3 := apin _ out_token y hy
  have h4 := apin _ out_valid y hy
  simp only [Apart] at h3 h4
  exact ⟨fun i hi => by rcases h3 with h | h <;> omega, fun i hi => by rcases h4 with h | h <;> omega⟩

end Lachesis.Sampler
