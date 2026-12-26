import Kernels.Sampler.Scan.Basic

/-! # What a half of the scan computes -/

namespace Lachesis.Sampler
open text (program decoded)
open Front Lockstep Lockstep.Read
open Sampling (Less Weigh add_val)

variable {ℓ : KLaunch} {c : Fin ℓ.nctas} {C : Nat → Cfg ℓ.nthreads} {r : Nat → Fin ℓ.nthreads → StepOut Loc} {b e : Nat}

set_option maxRecDepth 4000

both

/-- **The half's start**: every thread holds the threshold, the target and the weight so far, its last token above the
threshold, and its four tokens of the chunk with their probabilities, 0 past the row's end. -/
structure Start (K : Task) (C : Cfg ℓ.nthreads) : Prop where
  floats : ∀ j < K.n, K.P j < 2 ^ 32
  pos : Pos K.x
  small : K.n < 2 ^ 32
  top : 4096 * (K.i + 1) ≤ 2 ^ 32
  more : 4096 * K.i < K.n
  vocab : ∀ u, V C u 11 = K.n
  low : ∀ u, V C u 176 = K.x
  target : ∀ u, V C u 285 = K.q
  weight : ∀ u, V C u r!286 = chunkSum (row K.P K.n) K.x K.i
  token : ∀ u : Fin ℓ.nthreads, V C u r!291 = 4096 * K.i + 4 * u
  p0 : ∀ u : Fin ℓ.nthreads, V C u r!300 = row K.P K.n (4096 * K.i + 4 * u)
  p1 : ∀ u : Fin ℓ.nthreads, V C u r!299 = row K.P K.n (4096 * K.i + 4 * u + 1)
  p2 : ∀ u : Fin ℓ.nthreads, V C u r!298 = row K.P K.n (4096 * K.i + 4 * u + 2)
  p3 : ∀ u : Fin ℓ.nthreads, V C u r!297 = row K.P K.n (4096 * K.i + 4 * u + 3)

section
variable (H : Shape ℓ) (S : Sweep table c b e C r) (lo : b ≤ l!332) (on : ∀ u, On C l!332 u) {K : Task} (I : Start K (C l!332))
include H S lo on I

omit H in
/-- The half writes none of these registers. -/
theorem Start.keep {q : Nat} (h1 : l!332 ≤ q) (h2 : q ≤ l!642) (hi : q ≤ e) : Start K (C q) := by
  have k : ∀ {x : Nat}, table.free x l!332 l!642 = true → ∀ u, V (C q) u x = V (C l!332) u x := fun {x} h u =>
    S.kept (Table.free_iff.mpr fun a m lo => by have := Table.free_iff.mp h a m lo; omega) lo h1 hi u
  exact { I with
    vocab := fun u => (k (by by_reduction) u).trans (I.vocab u)
    low := fun u => (k (by by_reduction) u).trans (I.low u)
    target := fun u => (k (by by_reduction) u).trans (I.target u)
    weight := fun u => (k (by by_reduction) u).trans (I.weight u)
    token := fun u => (k (by by_reduction) u).trans (I.token u)
    p0 := fun u => (k (by by_reduction) u).trans (I.p0 u)
    p1 := fun u => (k (by by_reduction) u).trans (I.p1 u)
    p2 := fun u => (k (by by_reduction) u).trans (I.p2 u)
    p3 := fun u => (k (by by_reduction) u).trans (I.p3 u) }

/-- Each thread's four probabilities, those not above the threshold taken as 0. -/
theorem masked (hi : l!362 ≤ e) (u : Fin ℓ.nthreads) :
    V (C l!362) u r!304 = K.kept (4096 * K.i + 4 * u) ∧ V (C l!362) u r!308 = K.kept (4096 * K.i + 4 * u + 1) ∧
      V (C l!362) u r!314 = K.kept (4096 * K.i + 4 * u + 2) ∧ V (C l!362) u r!320 = K.kept (4096 * K.i + 4 * u + 3) := by
  have I := I.keep S lo on (q := l!362) (by omega) (by omega) hi
  have two : ∀ {y z w : Nat}, y = (if Less K.x w then 0 else 1) → z = (if y = 0 then w else 0) → z = if Less K.x w then w else 0 := by
    intro y z w h1 h2; subst h1 h2; cases Less K.x w <;> rfl
  exact ⟨two (leu_eq (line% S (on u) l!334 l!362 [I.low u, I.p0 u])) (line% S (on u) l!335 l!362 [I.p0 u]),
    two (leu_eq (line% S (on u) l!338 l!362 [I.low u, I.p1 u])) (line% S (on u) l!339 l!362 [I.p1 u]),
    two (leu_eq (line% S (on u) l!344 l!362 [I.low u, I.p2 u])) (line% S (on u) l!345 l!362 [I.p2 u]),
    two (leu_eq (line% S (on u) l!350 l!362 [I.low u, I.p3 u])) (line% S (on u) l!351 l!362 [I.p3 u])⟩

/-- Their sum. -/
theorem owns (hi : l!362 ≤ e) (u : Fin ℓ.nthreads) : V (C l!362) u r!327 = own (row K.P K.n) K.x K.i u := by
  obtain ⟨m0, m1, m2, m3⟩ := masked H S lo on I hi u
  exact own_eq (row_lt I.floats) I.pos m0 m1 m2 m3 (.of (line% S (on u) l!356 l!362)) (.of (line% S (on u) l!357 l!362)) (.of (line% S (on u) l!358 l!362))

/-- **The warp's sum**, in its lane 0. -/
theorem warp (hi : l!381 ≤ e) {w : Nat} (hw : w < 32) :
    col (C l!381) r!349 (32 * w) = halved (own (row K.P K.n) K.x K.i) 5 (32 * w) := by
  have n := H.threads
  refine halved_eq (own_pos (row_lt I.floats) I.pos K.i) (v₀ := col (C l!381) r!327) (v₁ := col (C l!381) r!331) (v₂ := col (C l!381) r!335) (v₃ := col (C l!381) r!339)
    (v₄ := col (C l!381) r!343) (fun t ht => ?_) ?_ ?_ ?_ ?_ ?_
  · have h := owns H S lo on I (by omega) ⟨t, by omega⟩
    rwa [← S.kept (q := l!381) (by by_reduction) (by omega) (by omega) hi, col_eq] at h
  · halving (ℓ.nthreads) S on l!362 l!363 l!381 l!359 l!360 (rfl : True = True)
  · halving (ℓ.nthreads) S on l!366 l!367 l!381 l!365 l!360 (fun u : Fin ℓ.nthreads => line% S (on u) l!364 l!381)
  · halving (ℓ.nthreads) S on l!370 l!371 l!381 l!369 l!360 (fun u : Fin ℓ.nthreads => line% S (on u) l!368 l!381)
  · halving (ℓ.nthreads) S on l!374 l!375 l!381 l!373 l!360 (fun u : Fin ℓ.nthreads => line% S (on u) l!372 l!381)
  · halving (ℓ.nthreads) S on l!378 l!379 l!381 l!377 l!360
      (fun u : Fin ℓ.nthreads => And.intro (line% S (on u) l!376 l!381) (line% S (on u) l!380 l!381).symm)

end

section
variable (H : Shape ℓ) (S : Sweep table c b e C r) (snd : Sound (c := c) written fixed (C b)) (lo : b ≤ l!332)
  (on : ∀ u, On C l!332 u)
include H S snd lo on

/-- Lane 0 of each warp stores its warp's sum. -/
theorem on382 (hi : l!382 ≤ e) (u : Fin ℓ.nthreads) : On C l!382 u ↔ u.val % 32 = 0 := by who H S snd on c u l!381 l!382 r!302

theorem on427 (hi : l!427 ≤ e) (u : Fin ℓ.nthreads) : On C l!427 u ↔ u.val = 0 := by who H S snd on c u l!426 l!427 r!350

/-- After the barrier the array holds the warps' sums. -/
theorem words385 (hi : l!385 ≤ e) : Words c (C l!385) 4 32 fun w => col (C l!385) r!349 (32 * w) % 2 ^ 32 := by
  intro w hw
  have n := H.threads
  let u : Fin ℓ.nthreads := ⟨32 * w, by omega⟩
  have here := (on382 H S snd lo on (by omega) u).mpr (show 32 * w % 32 = 0 by omega)
  have h := store% S here l!382 l!385
  rw [fix% S snd (on u) 150 l!385, r150 H, col_eq] at h
  have e : (1024 + 4 * (u.val / 32) + 32) % 4294967296 - 1024 = 32 + 4 * w := by
    show (1024 + 4 * (32 * w / 32) + 32) % 4294967296 - 1024 = _; omega
  rwa [e] at h

omit H on in
/-- **Thread 0's sum over the warps**, from what it reads. -/
theorem chain {u : Fin ℓ.nthreads} (hi : l!426 ≤ e) (on' : On C l!386 u) {v g : Nat → Nat} (words : Words c (C l!385) 4 32 v)
    (first : v 0 = V (C l!387) u r!349) (pos : ∀ w, Pos (g w)) (sums : ∀ w < 32, v w = g w) : V (C l!426) u r!349 = chained g 31 := by
  have t := first.symm.trans (sums 0 (by omega))
  have join : ∀ {w s z}, 0 < w → w < 32 → s = chained g (w - 1) → Plus s (v w) z → z = chained g (w + 1 - 1) := fun {w s z} p hw hs a => by
    obtain ⟨w, rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
    rw [sums _ hw, hs] at a
    exact a.eq (chained_pos pos w) (pos (w + 1))
  gather_ 1 0 (fun w s => s = chained g (w - 1)) Plus join words
    (during S (p := l!385) (z := l!426) (by by_reduction) (by omega) hi) Plus.of S on' l!426 t
    [l!386 1 1, l!388 2 2, l!391 4 4, l!396 4 8, l!401 4 12, l!406 4 16, l!411 4 20, l!416 4 24, l!421 4 28]
  exact t

/-- **The weight so far**, the same in every thread, and whether it passes the target. -/
theorem total {K : Task} (I : Start K (C l!332)) (hi : l!432 ≤ e) : (∀ u, V (C l!432) u r!413 = chunkSum (row K.P K.n) K.x (K.i + 1)) ∧
    ∀ u, V (C l!432) u r!414 = if Less K.q (chunkSum (row K.P K.n) K.x (K.i + 1)) then 0 else 1 := by
  have n := H.threads
  let u₀ : Fin ℓ.nthreads := ⟨0, by omega⟩
  have on₀ : On C l!386 u₀ := (show On C l!386 u₀ ↔ u₀.val = 0 by who H S snd on c u₀ l!385 l!386 r!350).mpr rfl
  -- thread 0's chain
  have pos := own_pos (row_lt I.floats) I.pos K.i
  have sum : V (C l!426) u₀ r!349 = whole (own (row K.P K.n) K.x K.i) := by
    refine chain S snd lo (by omega) on₀ (words385 H S snd lo on (by omega)) ?_ (fun w => halved_pos pos 5 _) fun w hw => ?_
    · have h := warp H S lo on I (by omega) (show 0 < 32 by decide)
      have k := S.kept (p := l!381) (q := l!385) (x := r!349) (by by_reduction) (by omega) (by omega) (by omega) u₀
      have k' := S.kept (p := l!385) (q := l!387) (x := r!349) (by by_reduction) (by omega) (by omega) (by omega) u₀
      rw [k', ← Nat.mod_eq_of_lt (a := V (C l!385) u₀ r!349) (b := 2 ^ 32) (by rw [k, col_eq, show col (C l!381) r!349 0 = _ from h]; exact (halved_pos pos 5 _).lt), col_eq]
    · have h := warp H S lo on I (by omega) hw
      have k := S.kept (p := l!381) (q := l!385) (x := r!349) (by by_reduction) (by omega) (by omega) (by omega) ⟨32 * w, by omega⟩
      rw [col_eq, col_eq] at k
      rw [show col (C l!385) r!349 (32 * w) = col (C l!381) r!349 (32 * w) from k, h, Nat.mod_eq_of_lt (halved_pos pos 5 _).lt]
  -- everyone reads it
  have read : ∀ u, V (C l!432) u r!412 = V (C l!426) u₀ r!349 := fun u => by
    have put := store% S ((on427 H S snd lo on (by omega) u₀).mpr rfl) l!427 l!426
    have got := line% S (on u) l!429 l!432
    rw [keep32 (by rw [sum]; exact whole_pos.lt)] at put
    exact got.unique put
  have all : ∀ u, V (C l!432) u r!413 = chunkSum (row K.P K.n) K.x (K.i + 1) := fun u =>
    (Plus.of (line% S (on u) l!430 l!432 [I.weight u, (read u).trans sum])).eq (chunkSum_pos _) whole_pos
  exact ⟨all, fun u => leu_eq (line% S (on u) l!431 l!432 [all u, I.target u])⟩

end

both_end

end Lachesis.Sampler
