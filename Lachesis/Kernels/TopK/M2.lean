import Kernels.TopK.Keys

/-! # The histogram of a middle row -/

namespace Lachesis.TopK
open Front
variable {k : KLaunch} {d : KDecoded}

/-! ## The text's tree, vector by vector -/

def aA (b K : Nat) : Nat := dis 32 (AluOp.apply (.add 32) [b, AluOp.apply (.and 32) [AluOp.apply (.shr 32 false) [K, 2], 16380]]) 288
def aB (b K : Nat) : Nat := dis 32 (AluOp.apply (.add 32) [b, AluOp.apply (.shl 32) [AluOp.apply (.shr 32 false) [K, 20], 2]]) 288
def aC (b K : Nat) : Nat := dis 32 (AluOp.apply (.add 32) [b, AluOp.apply (.shl 32) [AluOp.apply (.and 32) [AluOp.apply (.shr 32 false) [K, 4], 4095], 2]]) 288
def aD (b K : Nat) : Nat := dis 32 (AluOp.apply (.add 32) [b, AluOp.apply (.and 32) [AluOp.apply (.shr 32 false) [K, 18], 16380]]) 288
def aE (b K : Nat) : Nat := dis 32 (AluOp.apply (.add 32) [b, AluOp.apply (.and 32) [AluOp.apply (.shl 32) [AluOp.apply (.shr 32 false) [K, 4], 2], 16380]]) 288

abbrev leL (L c : Nat) : Nat := AluOp.apply (.setp .le 32 true) [L, c]
abbrev bump (a : Nat) (K : Tree) : Tree := .act (.atom (.alu (.add 32)) a 1) fun _ => K

/-- One vector: its four scores' bins are counted, as far as the row goes. -/
def vecT (L u w c0 c1 c2 c3 : Nat) (A0 A1 A2 A3 : Nat → Nat) (D K : Nat → Nat → Tree) : Tree :=
  .act (.pick cvF (cvI u)) fun a => .act (.pick cvF (cvI w)) fun b =>
    br (leL L c0) (bump (A0 (ky (a.getD 0 0))) (br (leL L c1) (bump (A1 (ky (a.getD 0 0))) (br (leL L c2) (bump (A2 (ky (b.getD 0 0))) (br (leL L c3) (bump (A3 (ky (b.getD 0 0))) (K (a.getD 0 0) (b.getD 0 0)))
      (D (a.getD 0 0) (b.getD 0 0)))) (D (a.getD 0 0) (b.getD 0 0)))) (D (a.getD 0 0) (b.getD 0 0)))) (D (a.getD 0 0) (b.getD 0 0))

/-- What follows the histogram: the first pair's bins are kept. -/
noncomputable def T450' {t : Thread k} (F L N : Nat) (R : Nat → Nat) (K0 K1 : Nat) : Tree :=
  T450 (t := t) F L N (R 3) (R 2) (R 5) (R 4) (R 7) (R 6) (AluOp.apply (.shl 32) [R 0, 16]) (AluOp.apply (.and 32) [R 0, 4294901760]) K0 (AluOp.apply (.shr 32 false) [K0, 20]) (AluOp.apply (.shl 32) [R 1, 16]) (AluOp.apply (.and 32) [R 1, 4294901760])
    (AluOp.apply (.and 32) [AluOp.apply (.shr 32 false) [K1, 4], 4095]) (AluOp.apply (.shr 32 false) [K1, 20])

theorem T193_next {t : Thread k} (F L N : Nat) (R : Nat → Nat) : (T193 (t := t) F L N (R 1) (R 0) (R 3) (R 2) (R 5) (R 4) (R 7) (R 6)).next [] =
    vecT L (R 0) (R 1) (v54 k t) (v178 k t) (v184 k t) (v190 k t) (aA (v50 k t)) (aB (v50 k t)) (aC (v50 k t)) (aB (v50 k t)) (fun a b => T450' (t := t) F L N R (ky a) (ky b)) fun a b =>
    vecT L (R 2) (R 3) (v76 k t) (v85 k t) (v89 k t) (v81 k t) (aA (v50 k t)) (aD (v50 k t)) (aE (v50 k t)) (aD (v50 k t)) (fun _ _ => T450' (t := t) F L N R (ky a) (ky b)) fun _ _ =>
    vecT L (R 4) (R 5) (v96 k t) (v105 k t) (v109 k t) (v101 k t) (aA (v50 k t)) (aD (v50 k t)) (aE (v50 k t)) (aD (v50 k t)) (fun _ _ => T450' (t := t) F L N R (ky a) (ky b)) fun _ _ =>
    vecT L (R 6) (R 7) (v116 k t) (v125 k t) (v129 k t) (v121 k t) (aA (v50 k t)) (aD (v50 k t)) (aE (v50 k t)) (aD (v50 k t)) (fun _ _ => T450' (t := t) F L N R (ky a) (ky b)) fun _ _ => T450' (t := t) F L N R (ky a) (ky b) :=
  by unfold T193; rfl

theorem and_shr {K m : Nat} (hK : K < 2 ^ 32) (hm : m + 14 ≤ 32) : AluOp.apply (.and 32) [AluOp.apply (.shr 32 false) [K, m], 16380] = 4 * (K / 2 ^ (m + 2) % 4096) := by
  rw [a_and, a_shr, Nat.mod_eq_of_lt hK, Nat.mod_eq_of_lt (show m < 2 ^ 32 by omega), show Nat.min m 32 = m from Nat.min_eq_left (by omega), Nat.shiftRight_eq_div_pow]
  have : (K / 2 ^ m) &&& 16380 = 4 * (K / 2 ^ (m + 2) % 4096) := by
    refine Nat.eq_of_testBit_eq fun i => ?_
    have hc : (16380 : Nat).testBit i = (decide (2 ≤ i) && decide (i < 14)) := by
      by_cases hi : i < 14
      · interval_cases i <;> rfl
      · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 16380 < 2 ^ 14 by decide) (Nat.pow_le_pow_right (by decide) (by omega)))]; simp [hi]
    rw [Nat.testBit_and, hc, show 4 * (K / 2 ^ (m + 2) % 4096) = (K / 2 ^ (m + 2) % 2 ^ 12) * 2 ^ 2 by omega, Nat.testBit_mul_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
    by_cases h2 : 2 ≤ i
    · rw [show i - 2 + (m + 2) = i + m by omega]
      by_cases h3 : i < 14
      · simp [h2, h3, show i - 2 < 12 by omega]
      · simp [h2, h3, show ¬i - 2 < 12 by omega]
    · simp [h2]
  rw [this]; omega

theorem hist_adr {x : Nat} (hx : x < 4096) : dis 32 (AluOp.apply (.add 32) [1280, 4 * x]) 288 = 1280 + (288 + 4 * x) := by
  rw [a_add, Nat.mod_eq_of_lt (by omega)]
  exact (disp (j := 288) (by omega)).trans (by omega)
theorem lo_lt (K : Nat) : lo K < 4096 := Nat.mod_lt _ (by decide)
theorem hi_lt {K : Nat} (hK : K < 2 ^ 32) : hi K < 4096 := by unfold hi; omega
theorem shr20 {K : Nat} (hK : K < 2 ^ 32) : AluOp.apply (.shr 32 false) [K, 20] = hi K := by
  rw [a_shr, Nat.mod_eq_of_lt hK]; change K >>> 20 = _; rw [Nat.shiftRight_eq_div_pow]; rfl
theorem shr4 {K : Nat} (hK : K < 2 ^ 32) : AluOp.apply (.shr 32 false) [K, 4] = K / 16 := by
  rw [a_shr, Nat.mod_eq_of_lt hK]; change K >>> 4 = _; rw [Nat.shiftRight_eq_div_pow]
theorem lo_eq {K : Nat} (hK : K < 2 ^ 32) : AluOp.apply (.and 32) [AluOp.apply (.shr 32 false) [K, 4], 4095] = lo K := by
  rw [shr4 hK, a_and, show (4095 : Nat) = 2 ^ 12 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; unfold lo; omega

theorem aA_eq {K : Nat} (hK : K < 2 ^ 32) : aA 1280 K = 1280 + (288 + 4 * lo K) := by
  unfold aA; rw [and_shr hK (by omega)]; exact hist_adr (lo_lt K)
theorem aD_eq {K : Nat} (hK : K < 2 ^ 32) : aD 1280 K = 1280 + (288 + 4 * hi K) := by
  unfold aD; rw [and_shr hK (by omega), show K / 2 ^ (18 + 2) % 4096 = hi K by unfold hi; omega]; exact hist_adr (hi_lt hK)
theorem aB_eq {K : Nat} (hK : K < 2 ^ 32) : aB 1280 K = 1280 + (288 + 4 * hi K) := by
  have := hi_lt hK
  unfold aB; rw [shr20 hK, a_shl, show hi K * 2 ^ Nat.min (2 % 2 ^ 32) 32 % 2 ^ 32 = 4 * hi K by simp only [show Nat.min (2 % 2 ^ 32) 32 = 2 from rfl]; omega]; exact hist_adr this
theorem aC_eq {K : Nat} (hK : K < 2 ^ 32) : aC 1280 K = 1280 + (288 + 4 * lo K) := by
  have := lo_lt K
  unfold aC; rw [lo_eq hK, a_shl, show lo K * 2 ^ Nat.min (2 % 2 ^ 32) 32 % 2 ^ 32 = 4 * lo K by simp only [show Nat.min (2 % 2 ^ 32) 32 = 2 from rfl]; omega]; exact hist_adr this
theorem aE_eq {K : Nat} (hK : K < 2 ^ 32) : aE 1280 K = 1280 + (288 + 4 * lo K) := by
  unfold aE
  have : AluOp.apply (.and 32) [AluOp.apply (.shl 32) [AluOp.apply (.shr 32 false) [K, 4], 2], 16380] = 4 * lo K := by
    have h1 : AluOp.apply (.shl 32) [AluOp.apply (.shr 32 false) [K, 4], 2] = AluOp.apply (.shr 32 false) [K / 16 * 4, 0] := by
      rw [shr4 hK, a_shl, a_shr]; simp only [show Nat.min (2 % 2 ^ 32) 32 = 2 from rfl, show Nat.min (0 % 2 ^ 32) 32 = 0 from rfl, Nat.shiftRight_zero]; norm_num
    rw [h1, and_shr (by omega) (by omega)]; unfold lo; omega
  rw [this]; exact hist_adr (lo_lt K)

section
variable (h : Setup k d) (t : Thread k)
include h
theorem s178 : v178 k t = 1 + 4 * t.2.val := by have := h.tid t; simp only [v178, a_add, s76 h t]; omega
theorem s184 : v184 k t = 2 + 4 * t.2.val := by have := h.tid t; simp only [v184, a_add, s76 h t]; omega
theorem s190 : v190 k t = 3 + 4 * t.2.val := by have := h.tid t; simp only [v190, a_add, s76 h t]; omega
theorem s235 : v85 k t = 4097 + 4 * t.2.val := by have := h.tid t; simp only [v85, a_add, s76 h t]; omega
theorem s242 : v89 k t = 4098 + 4 * t.2.val := by have := h.tid t; simp only [v89, a_add, s76 h t]; omega
theorem s249 : v81 k t = 4099 + 4 * t.2.val := by have := h.tid t; simp only [v81, a_add, s76 h t]; omega
theorem s295 : v105 k t = 8193 + 4 * t.2.val := by have := h.tid t; simp only [v105, a_add, s76 h t]; omega
theorem s302 : v109 k t = 8194 + 4 * t.2.val := by have := h.tid t; simp only [v109, a_add, s76 h t]; omega
theorem s309 : v101 k t = 8195 + 4 * t.2.val := by have := h.tid t; simp only [v101, a_add, s76 h t]; omega
theorem s355 : v125 k t = 12289 + 4 * t.2.val := by have := h.tid t; simp only [v125, a_add, s76 h t]; omega
theorem s362 : v129 k t = 12290 + 4 * t.2.val := by have := h.tid t; simp only [v129, a_add, s76 h t]; omega
theorem s369 : v121 k t = 12291 + 4 * t.2.val := by have := h.tid t; simp only [v121, a_add, s76 h t]; omega
end

/-! ## What a thread counts -/

/-- Its `i`-th score; that score's bin. -/
def ix (q i : Nat) : Nat := 4 * q + 4096 * (i / 4) + i % 4
/-- A score's bits, as they are kept with a tied one. -/
def sv (R : Nat → Nat) (i : Nat) : Nat := if i % 2 = 0 then AluOp.apply (.shl 32) [R (i / 2), 16] else AluOp.apply (.and 32) [R (i / 2), 4294901760]
theorem halves {x y : Nat} (hx : x < 65536) (hy : y < 65536) : AluOp.apply (.shl 32) [x + 65536 * y, 16] = x * 65536 ∧ AluOp.apply (.and 32) [x + 65536 * y, 4294901760] = y * 65536 := by
  constructor
  · rw [a_shl, show Nat.min (16 % 2 ^ 32) 32 = 16 from rfl]; omega
  · rw [a_and, show 4294901760 = (2 ^ 16 - 1) * 2 ^ 16 from rfl, and_high]; norm_num; omega
/-- The words of thread `q` hold its scores. -/
def Halves (k : KLaunch) (d : KDecoded) (ρ L q : Nat) (R : Nat → Nat) : Prop := ∀ i < 8, Duo k d ρ L (ix q (2 * i)) (R i)
noncomputable def bn (R : Nat → Nat) (i : Nat) : Nat := if i % 2 = 0 then lo (key (R (i / 2))) else hi (key (R (i / 2)))
theorem Halves.sv {ρ L q i : Nat} {R : Nat → Nat} (h : Halves k d ρ L q R) (hi : i < 16) (hL : ix q i < L) : sv R i = sco k d ρ (ix q i) * 65536 := by
  obtain ⟨v0, h0, v1, h1, e, g0, g1⟩ := h (i / 2) (by omega)
  unfold TopK.sv; rw [e, (halves h0 h1).1, (halves h0 h1).2]
  split
  · rw [← show ix q (2 * (i / 2)) = ix q i by unfold ix; omega] at hL ⊢; rw [g0 hL]
  · rw [← show ix q (2 * (i / 2)) + 1 = ix q i by unfold ix; omega] at hL ⊢; rw [g1 hL]
theorem bn_lt (R : Nat → Nat) (i : Nat) : bn R i < 4096 := by unfold bn; split; exacts [lo_lt _, hi_lt (key_lt _)]

/-- The log after `m` counts. -/
def Tk (c q L : Nat) (R : Nat → Nat) (m : Nat) (es : List Eff) : Prop :=
  (∀ i < m, ix q i < L) ∧ ∃ x : Nat → Nat, es = (List.range m).map fun i => .tick (wd c (288 + 4 * bn R i)) (.alu (.add 32)) 1 (x i)
theorem Tk.step {c q L m : Nat} {R : Nat → Nat} {es : List Eff} (h : Tk c q L R m es) (hL : ix q m < L) {b x : Nat} (hb : b = bn R m) : Tk c q L R (m + 1) (es ++ [.tick (wd c (288 + 4 * b)) (.alu (.add 32)) 1 x]) := by
  subst hb
  obtain ⟨h1, x', rfl⟩ := h
  refine ⟨fun i hi => ?_, fun i => if i < m then x' i else x, ?_⟩
  · by_cases he : i = m
    · rw [he]; exact hL
    · exact h1 i (by omega)
  · rw [List.range_succ, List.map_append]
    congr 1
    · exact List.map_congr_left fun i hi => by beta_reduce; rw [ite_eq_left (List.mem_range.1 hi)]
    · simp

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) {M : Mem} {rd : Nat → Loc → Prop} {Q : List Eff → Tree → Prop} {q n L : Nat} {R : Nat → Nat} {g u w c0 c1 c2 c3 : Nat} {A0 A1 A2 A3 : Nat → Nat} {D K : Nat → Nat → Tree}
include h hρ
variable (hq : q < 1024) (hL : L ≤ 16384) (hg : g < 4) (hu : u = R (2 * g)) (hw : w = R (2 * g + 1)) (h0 : c0 = ix q (4 * g)) (h1 : c1 = ix q (4 * g + 1)) (h2 : c2 = ix q (4 * g + 2)) (h3 : c3 = ix q (4 * g + 3))
  (a0 : ∀ K < 2 ^ 32, A0 K = 1280 + (288 + 4 * lo K)) (a1 : ∀ K < 2 ^ 32, A1 K = 1280 + (288 + 4 * hi K)) (a2 : ∀ K < 2 ^ 32, A2 K = 1280 + (288 + 4 * lo K)) (a3 : ∀ K < 2 ^ 32, A3 K = 1280 + (288 + 4 * hi K))
include hq hL hg hu hw h0 h1 h2 h3 a0 a1 a2 a3

theorem Lw.vec {es : List Eff} (hM : ∀ b < 4096, ∃ x < 2 ^ 32, Holds4 M (blk h hρ 0) (288 + 4 * b) x) (hes : Tk (blk h hρ 0) q L R (4 * g) es)
    (hD : ∀ a b es' m, m < 16 → L ≤ ix q m → Tk (blk h hρ 0) q L R m es' → ky a = key u → ky b = key w → Lw (fun q => env k d (th h (blk h hρ 0) q)) M rd q Q n es' (D a b))
    (hK : ∀ a b es', Tk (blk h hρ 0) q L R (4 * g + 4) es' → ky a = key u → ky b = key w → Lw (fun q => env k d (th h (blk h hρ 0) q)) M rd q Q n es' (K a b)) :
    Lw (fun q => env k d (th h (blk h hρ 0) q)) M rd q Q (n + 6) es (vecT L u w c0 c1 c2 c3 A0 A1 A2 A3 D K) := by
  have hix {i : Nat} (hi : i < 16) : ix q i < 2 ^ 31 := by unfold ix; omega
  have b0 : lo (key u) = bn R (4 * g) := by unfold bn; rw [ite_eq_left (by omega), hu, show 4 * g / 2 = 2 * g by omega]
  have b1 : hi (key u) = bn R (4 * g + 1) := by unfold bn; rw [ite_eq_right (by omega), hu, show (4 * g + 1) / 2 = 2 * g by omega]
  have b2 : lo (key w) = bn R (4 * g + 2) := by unfold bn; rw [ite_eq_left (by omega), hw, show (4 * g + 2) / 2 = 2 * g + 1 by omega]
  have b3 : hi (key w) = bn R (4 * g + 3) := by unfold bn; rw [ite_eq_right (by omega), hw, show (4 * g + 3) / 2 = 2 * g + 1 by omega]
  have kl := key_lt u; have kw := key_lt w
  have l0 := lo_lt (key u); have l1 := hi_lt kl; have l2 := lo_lt (key w); have l3 := hi_lt kw
  have hL' : L < 2 ^ 31 := by omega
  unfold vecT
  refine .pick (cv_some u) fun a ha => .pick (cv_some w) fun b hb => ?_
  simp only [List.getD_cons_zero, key_eq ha, key_eq hb, leL, h0, h1, h2, h3, c_le hL' (hix (show 4 * g < 16 by omega)), c_le hL' (hix (show 4 * g + 1 < 16 by omega)), c_le hL' (hix (show 4 * g + 2 < 16 by omega)), c_le hL' (hix (show 4 * g + 3 < 16 by omega)), a0 _ kl, a1 _ kl, a2 _ kw, a3 _ kw]
  have hlt {i : Nat} (hi : i < 16) (hb : ¬L ≤ ix q i) : ix q i < L := by omega
  refine Lw.br' (fun hb0 => ?_) fun hb0 => (hD a b _ _ (by omega) (ind_ne.1 hb0) hes (key_eq ha) (key_eq hb)).mono (by omega)
  refine Lw.atomS h hρ (n := n + 3) rfl (by omega) (by omega) (hM _ l0) fun x0 _ => ?_
  have e1 := hes.step (hlt (by omega) (ind_eq.1 hb0)) b0 (x := x0)
  refine Lw.br' (fun hb1 => ?_) fun hb1 => (hD a b _ _ (by omega) (ind_ne.1 hb1) e1 (key_eq ha) (key_eq hb)).mono (by omega)
  refine Lw.atomS h hρ (n := n + 2) rfl (by omega) (by omega) (hM _ l1) fun x1 _ => ?_
  have e2 := e1.step (hlt (by omega) (ind_eq.1 hb1)) b1 (x := x1)
  refine Lw.br' (fun hb2 => ?_) fun hb2 => (hD a b _ _ (by omega) (ind_ne.1 hb2) e2 (key_eq ha) (key_eq hb)).mono (by omega)
  refine Lw.atomS h hρ (n := n + 1) rfl (by omega) (by omega) (hM _ l2) fun x2 _ => ?_
  have e3 := e2.step (hlt (by omega) (ind_eq.1 hb2)) b2 (x := x2)
  refine Lw.br' (fun hb3 => ?_) fun hb3 => (hD a b _ _ (by omega) (ind_ne.1 hb3) e3 (key_eq ha) (key_eq hb)).mono (by omega)
  refine Lw.atomS h hρ (n := n) rfl (by omega) (by omega) (hM _ l3) fun x3 _ => ?_
  exact hK a b _ (e3.step (hlt (by omega) (ind_eq.1 hb3)) b3) (key_eq ha) (key_eq hb)

/-- Whatever it is told, a thread adds only to the histogram. -/
theorem Free.vec {R' : Loc → Prop} (hD : ∀ a b, Free (env k d (th h (blk h hρ 0) q)) (mem0 k d) (Given k) R' (fun l => ∃ b < 4096, l ∈ wd (blk h hρ 0) (288 + 4 * b)) [] (0 + 1024 * 0) 0 (D a b))
    (hK : ∀ a b, Free (env k d (th h (blk h hρ 0) q)) (mem0 k d) (Given k) R' (fun l => ∃ b < 4096, l ∈ wd (blk h hρ 0) (288 + 4 * b)) [] (0 + 1024 * 0) 0 (K a b)) :
    Free (env k d (th h (blk h hρ 0) q)) (mem0 k d) (Given k) R' (fun l => ∃ b < 4096, l ∈ wd (blk h hρ 0) (288 + 4 * b)) [] (0 + 1024 * 0) 0 (vecT L u w c0 c1 c2 c3 A0 A1 A2 A3 D K) := by
  have at_ {b a : Nat} {T : Tree} (hb : b < 4096) (ha : a = 1280 + (288 + 4 * b)) (hT : Free (env k d (th h (blk h hρ 0) q)) (mem0 k d) (Given k) R' (fun l => ∃ b < 4096, l ∈ wd (blk h hρ 0) (288 + 4 * b)) [] (0 + 1024 * 0) 0 T) :
      Free (env k d (th h (blk h hρ 0) q)) (mem0 k d) (Given k) R' (fun l => ∃ b < 4096, l ∈ wd (blk h hρ 0) (288 + 4 * b)) [] (0 + 1024 * 0) 0 (bump a T) :=
    .inr (.inl ⟨atom_into h hρ ha (by omega) (by omega) fun l hl => ⟨⟨b, hb, hl⟩, by simp⟩, fun _ _ => hT⟩)
  unfold vecT
  refine .inr (.inl ⟨trivial, fun a _ => .inr (.inl ⟨trivial, fun b _ => ?_⟩)⟩)
  have kl := ky_lt (a.getD 0 0); have kw := ky_lt (b.getD 0 0)
  exact Free.br' (fun _ => at_ (lo_lt _) (a0 _ kl) (Free.br' (fun _ => at_ (hi_lt kl) (a1 _ kl) (Free.br' (fun _ => at_ (lo_lt _) (a2 _ kw) (Free.br' (fun _ => at_ (hi_lt kw) (a3 _ kw) (hK _ _)) fun _ => hD _ _)) fun _ => hD _ _)) fun _ => hD _ _)) fun _ => hD _ _
end
end Lachesis.TopK
