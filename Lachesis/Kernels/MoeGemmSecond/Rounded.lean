import Kernels.MoeGemmSecond.Summing
import Proofs.Kit.Value.Packed

/-! # The rounded sums in the store buffers

In a round the four warps that store load 16 tokens' sums for the tile's 128 rows of weight, round them, and lay them out as the output has them: for a token its 64 rows in a swizzled line of 128 bytes, in each half of the buffer.
-/

namespace Lachesis.MoeGemmSecond
open Front Exec GemmListener.Ring
open Flow (State)

variable {k : KLaunch} {d : KDecoded}

/-! ## The conversion -/

open Lachesis.Float (bf16 f32) in
theorem bf_bits {e : Float.Ex} {w : Nat} (h : bf16.round .rn false false e = some w) : w < 2 ^ 16 := by
  have hi : ∀ s, bf16.inf s = some (bf16.sign s + 0x7f80) := by intro s; cases s <;> rfl
  have hs : ∀ s, bf16.sign s ≤ 2 ^ 15 := by intro s; cases s <;> decide
  have hl : bf16.low = 0 := rfl
  cases e with
  | nan c => cases c <;> simp [Float.Fmt.round, hl] at h; rw [← h]; decide
  | inf s => simp [Float.Fmt.round, hi, hl] at h; have := hs s; omega
  | num s n d q =>
    have := hs s
    simp only [Float.Fmt.round, hi, show bf16.maxFin = 32639 from rfl, hl, pow_zero, mul_one, Option.map_id'] at h
    split_ifs at h <;> simp only [Option.some.injEq] at h <;> omega

open Lachesis.Float (bf16 f32) in
/-- Each half of a converted pair is its own number rounded, whatever the other is. -/
theorem bf_pair {hi lo y : Nat} (hg : toBf.gives [hi, lo] y) {i w : Nat} (hi' : i < 2) (hr : bf16.round .rn false false (f32.ex false (if i = 0 then lo else hi)) = some w) : bits y (16 * i) 16 = w := by
  let out := fun x => bf16.round .rn false false (f32.ex false x)
  let es := [out lo, out hi]
  have he : toBf.lanes [hi, lo] = some (bf16, es) := by simp [toBf, AluOp.lanes, CvtSrc.bits, CvtSrc.ex, cvtFtz, es, out, -Nat.reducePow]
  have hw {i w} (hi' : i < 2) (hr : bf16.round .rn false false (f32.ex false (if i = 0 then lo else hi)) = some w) : es[i]? = some (some w) := by
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> exact congrArg some hr
  unfold toBf at hg he
  simp only [AluOp.gives, AluOp.unspec, AluOp.apply, he, show bf16.bits = 16 from rfl] at hg
  by_cases hall : es.all (·.isSome) = true
  · rw [ite_eq_left hall] at hg
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (List.all_eq_true.1 hall (out lo) (by simp [es]))
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (List.all_eq_true.1 hall (out hi) (by simp [es]))
    have h₁ := bf_bits hu
    have h₂ := bf_bits hv
    have he' : y = cat 16 v u := by simpa [es, hu, hv, cat, Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt h₂, -Nat.reducePow] using beq_iff_eq.1 hg
    have hw := hw hi' hr
    rw [he', bits_cat hi' h₁ h₂]
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simpa [es, hu, hv] using hw
  · rw [ite_eq_right hall] at hg
    have h3 := (Bool.and_eq_true_iff.1 hg).2
    have h4 := List.all_eq_true.1 h3 (some w, i) (List.mem_zipIdx_iff_getElem?.2 (hw hi' hr))
    simpa [Nat.mul_comm] using h4

/-! ## Where an element lies in a half of the buffer -/

theorem xor16 {a y r : Nat} (hr : r < 16) : (16 * a + r) ^^^ (16 * y) = 16 * (a ^^^ y) + r := by
  have h1 : ((16 * a + r) ^^^ (16 * y)) / 2 ^ 4 = a ^^^ y := by rw [Nat.xor_div_two_pow]; congr 1 <;> omega
  have h2 : ((16 * a + r) ^^^ (16 * y)) % 2 ^ 4 = r := by rw [Nat.xor_mod_two_pow, show (16 * y) % 2 ^ 4 = 0 by omega, Nat.xor_zero]; omega
  omega

theorem spot_out {q1 q0 b : Nat} (h0 : q0 < 64) (hb : b < 2) : Mat.out.spot q1 q0 b = 128 * q1 + 16 * ((q0 / 8) ^^^ (q1 % 8)) + 2 * (q0 % 8) + b ∧ (q0 / 8) ^^^ (q1 % 8) < 8 := by
  have h8 : (q0 / 8) ^^^ (q1 % 8) < 2 ^ 3 := Nat.xor_lt_two_pow (by omega) (by omega)
  have e1 : Mat.out.spot q1 q0 b = (q1 * 128 + (q0 * 2 + b)) ^^^ (q1 * 128 + (q0 * 2 + b)) / 128 % 8 * 16 := by
    simp only [Mat.spot, Mat.box, Mat.elem]; rw [show q1 * (64 * 2) + q0 * 2 + b = q1 * 128 + (q0 * 2 + b) by omega]
  have e2 := xor_low (u := q1) (v := q0 * 2 + b) (t := q1 % 8 * 16) (by omega) (by omega)
  have e3 := xor16 (a := q0 / 8) (y := q1 % 8) (r := 2 * (q0 % 8) + b) (by omega)
  rw [show 16 * (q0 / 8) + (2 * (q0 % 8) + b) = q0 * 2 + b by omega, show 16 * (q1 % 8) = q1 % 8 * 16 by omega] at e3
  refine ⟨?_, h8⟩
  rw [e1, show (q1 * 128 + (q0 * 2 + b)) / 128 % 8 = q1 % 8 by omega, show q1 * 128 + (q0 * 2 + b) = 128 * q1 + (q0 * 2 + b) by omega, e2, e3]; omega

/-- The element for the row of weight `R` and the token `m` of tile `i`. -/
noncomputable def elemAt (k : KLaunch) (i R m : Nat) : Option Nat :=
  if 128 * rowOf k i + m < count k (expertOf k i) then product k (expertOf k i) (128 * rowOf k i + m) (tileX k i + R) else none

theorem elem_sum {i R m V : Nat} (h : elemAt k i R m = some V) : 128 * rowOf k i + m < count k (expertOf k i) ∧ ∃ s, sumAt k i R m 64 = some s ∧ Float.bf16.round .rn false false (Float.f32.ex false s) = some V := by
  unfold elemAt at h
  split at h
  · exact ⟨by assumption, Option.bind_eq_some_iff.1 h⟩
  · cases h

namespace Over
variable {runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E} {P Q : Thread k → List Rec} {ts : Thread k → List (Option Entry)} {F' : Thread k → List Entry} {z : Thread k → State}
variable (O : Over k d runs H P Q ts F' z) {t u : Thread k} {i i' j j' k' c o m n p q g g' β κ κ' : Nat} {x x' : Entry} {rc : Rec} {e e' a b w r f i0 i1 : E} {src : E} {y y' : Ev Loc} {l : Loc} {fp : Fp} {v : Val}
include O

set_option quotPrecheck false in
local notation "Doo" => Do k d runs P ts H

/-- What a warp that stores loads from a cell is the whole sum, where there is one. -/
theorem loaded {R h : Nat} (D : Doo t x i 0 (.issue .tcLd) i0) (hw : 3 < wp t) (hg : g < 8 * its k t.1) (hn : x.ph = 1 ∧ x.n = 64 * g + 6 + o + 4 * h ∧ o < 2 ∧ h < 2) (he : H.ev r = .unit i0 ⟨[.cell t.1 R (128 * (g / 8 % 2) + m)], .read .weak (.feed .tmem) v⟩)
    (hR : R < 128) (hm : m < 128) {M s : Nat} (hv : Loaded 4 v M) (hrow : 128 * rowOf k (t.1 + 148 * (g / 8)) + m < count k (expertOf k (t.1 + 148 * (g / 8)))) (hs : sumAt k (t.1 + 148 * (g / 8)) R m 64 = some s) : M = s := by
  have hc := O.W.set.cta t
  have hrd : H.Reads r := by simp [Exec.Reads, acc?, he, Op.reads]
  have hob : H.obj r = false := by simp [Exec.obj, acc?, he, Op.obj]
  have hrv : H.rv r = v := by simp [Exec.rv, acc?, he, Op.rv?]
  have hfr : (H.fp r)[0]? = some (.cell t.1 R (128 * (g / 8 % 2) + m)) := by simp [Exec.fp, he]
  obtain ⟨w', hrf⟩ := O.ha.wf.rf_total r _ hrd (List.mem_of_getElem? hfr)
  have h1 := O.load_from D hw rfl hg hn he hR (by omega) hrf
  have e : (16 * (g / 8) + 15) / 16 = g / 8 := by omega
  have h2 := O.sums hc 63 (16 * (g / 8) + 15) 3 (by omega) (by decide) w' h1 R hR m hm (by rw [e]; exact hrow) s (by rw [e]; exact hs)
  rw [e] at h2
  have := O.gets hrf h2 hfr hob
  rw [O.bits_cell, hrv] at this
  obtain ⟨N, hN⟩ := O.num hrd hob
  rw [hrv] at hN; subst hN
  change M = N % 2 ^ (8 * 4) at hv
  have h3 := Option.some.inj this
  simp only [bits] at h3
  rw [hv, ← h3]; simp

/-- **An element in the store buffer** is rounded from its sum: both its bytes are one store's. -/
theorem rounded (hc : c < 148) (hg : g < 8 * its k c) {q1 q0 h2 : Nat} (h1 : q1 < 16) (h0 : q0 < 64) (hh : h2 < 2) (hB : Play.Buf k d runs P ts H c g (4096 * (g % 2) + 2048 * h2 + Mat.out.spot q1 q0 0) 0 w) :
    Play.Buf k d runs P ts H c g (4096 * (g % 2) + 2048 * h2 + Mat.out.spot q1 q0 1) 0 w ∧ ∃ V < 2 ^ 16, (∀ b < 2, Leaves H w (sm c (4096 * (g % 2) + 2048 * h2 + Mat.out.spot q1 q0 b)) (bits V (8 * b) 8)) ∧
      ∀ v, elemAt k (c + 148 * (g / 8)) (64 * h2 + q0) (16 * (g % 8) + q1) = some v → V = v := by
  obtain ⟨s0, hx8⟩ := spot_out (q1 := q1) h0 (b := 0) (by decide)
  obtain ⟨s1, -⟩ := spot_out (q1 := q1) h0 (b := 1) (by decide)
  cases hB with
  | @mat t x i _ n rc h j D hs hj hc' hw hn hb hp =>
    subst hc'
    have hl : ln t < 32 := Nat.mod_lt _ (by decide)
    have hw8 := O.W.wp_lt t
    obtain ⟨X, Q', hX, hQ, hXe, hcell⟩ := cellAt_eq (w := wp t) (h := h) hl hb.2
    rw [hcell, s0] at hp
    -- the element's coordinates
    have hQ8 : Q' < 8 := by omega
    obtain ⟨c1, c2, c3, c4⟩ : q1 = 8 * h + Q' ∧ (q0 / 8) ^^^ (q1 % 8) = X ∧ h2 = wp t / 2 % 2 ∧ q0 % 8 = ln t / 4 := by
      generalize (q0 / 8) ^^^ (q1 % 8) = Y at *
      have b1 : ln t / 4 < 8 := by omega
      have b2 : wp t / 2 % 2 < 2 := by omega
      have b3 : q0 % 8 < 8 := by omega
      generalize ln t / 4 = A at *; generalize wp t / 2 % 2 = B at *; generalize q0 % 8 = C at *
      have hh2 := hb.1
      clear hXe hcell s0 s1 hs hj hn hQ
      omega
    have c5 : q0 / 8 = 4 * (wp t % 2) + j / 2 := by
      rw [hXe, show q1 % 8 = Q' by omega] at c2; exact xor_inj c2
    have ho : 4096 * (g % 2) + cellAt (wp t) (ln t) h j = 4096 * (g % 2) + 2048 * h2 + Mat.out.spot q1 q0 0 := by rw [hcell, s0, c2]; omega
    have hsp : Mat.out.spot q1 q0 1 = Mat.out.spot q1 q0 0 + 1 := by rw [s0, s1]
    refine ⟨.mat D hs hj rfl hw hn hb (by omega), n, ?_⟩
    obtain ⟨i1, x1, rc1, l, v, m, m', W, hs1, a1, a2, ⟨σ, a3⟩, a4, a5, a6, a7⟩ := O.stored_from hs hw hg hb.1 hn hb.2 hj
    have hn16 : n < 2 ^ 16 := by rw [a7]; unfold bits; exact Nat.mod_lt _ (Nat.two_pow_pos _)
    refine ⟨hn16, fun b hb' => ⟨b, ?_, ?_⟩, fun V hV => ?_⟩
    · simp only [Exec.fp, D.ev, Ev.fp]
      rw [by_get hb', ho]
      congr 2
      obtain rfl | rfl : b = 0 ∨ b = 1 := by omega
      · rfl
      · omega
    · rw [O.bits_sm, show H.wv w = .num n by simp [Exec.wv, acc?, D.ev, Op.mapR]]; rfl
    -- the load of its cell
    have hd := hs1.is
    unfold Is at hd; rw [a3] at hd
    obtain ⟨hlc, hown⟩ : (ldCells t.1 (ln t) ((wp t - 4) * 2 ^ 21 + 128 * (g / 8 % 2) + 16 * (g % 8) + 8 * h + 2 ^ 20 * (j / 4)))[j % 4]? = some l ∧ (rc1.own[0]?).bind (·[0]?) = some (.issue .tcLd) := by
      cases hd with
      | tcld hv =>
        refine ⟨?_, rfl⟩
        simp only [List.getElem?_cons_zero, Option.bind_some, List.getElem?_map, Option.map_eq_some_iff] at a4
        obtain ⟨⟨l', v'⟩, h6, h7⟩ := a4
        have := (List.getElem?_zip_eq_some.1 h6).1
        cases h7; exact this
    have hl' : l = .cell t.1 (64 * h2 + q0) (128 * (g / 8 % 2) + (16 * (g % 8) + q1)) := by
      unfold ldCells at hlc
      rw [List.getElem?_map, List.getElem?_range (Nat.mod_lt _ (by decide))] at hlc
      simp only [Option.map_some, Option.some.injEq] at hlc
      rw [← hlc]
      have hj8 := hb.2; have hh2 := hb.1
      clear hs hj hn hp hXe hcell s0 s1 ho hsp a4 a6 a7 D hx8 c2 hown hd hV
      have low : 128 * (g / 8 % 2) + 16 * (g % 8) + 8 * h < 2 ^ 16 := by omega
      have eA : (wp t - 4) * 2 ^ 21 + 128 * (g / 8 % 2) + 16 * (g % 8) + 8 * h + 2 ^ 20 * (j / 4) = 2 ^ 16 * (32 * (wp t - 4) + 16 * (j / 4)) + (128 * (g / 8 % 2) + 16 * (g % 8) + 8 * h) := by ring
      rw [Loc.cell.injEq, eA, Nat.mul_add_div (by decide), Nat.div_eq_of_lt low, Nat.mul_add_mod, Nat.mod_eq_of_lt low]
      clear eA low
      refine ⟨rfl, ?_, by omega⟩
      have e4 : wp t = 4 + 2 * (wp t / 2 % 2) + wp t % 2 := by omega
      have e5 : j / 2 = 2 * (j / 4) + j % 4 / 2 := by omega
      have e6 : q0 = 8 * (4 * (wp t % 2) + j / 2) + ln t / 4 := by omega
      omega
    subst hl'
    obtain ⟨r, i0, b, he, hi0, name, hbb⟩ := O.X.unit_event (t := t) (n := i1) (O.rec_at hs1) a4 (x := .issue .tcLd) (by simp only [ownAt, O.rec_at hs1, Option.bind_some]; exact hown)
    obtain ⟨fp', op'⟩ := b
    simp only [Access.mk.injEq] at hbb
    obtain ⟨rfl, hbb⟩ := hbb
    have : op' = .read .weak (.feed .tmem) v := by cases op' <;> simp [Op.mapR] at hbb ⊢; exact hbb
    subst this
    obtain ⟨hrow, s, hs', hV⟩ := elem_sum hV
    have hM := O.loaded (o := j / 4) (h := h) ⟨⟨_, hs1⟩, hi0⟩ hw hg ⟨a1, a2, by omega, hb.1⟩ he (by omega) (by omega) a5 hrow hs'
    subst hM
    rw [a7]
    by_cases hj2 : j % 2 = 0
    · rw [ite_eq_left hj2] at a6
      exact bf_pair a6 (Nat.mod_lt _ (by decide)) (by rw [ite_eq_left hj2]; exact hV)
    · rw [ite_eq_right hj2] at a6
      exact bf_pair a6 (Nat.mod_lt _ (by decide)) (by rw [ite_eq_right hj2]; exact hV)
end Over
end Lachesis.MoeGemmSecond
