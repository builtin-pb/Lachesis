import Proofs.Snapshot.Sampling.Reals

/-!
# The interval narrows, and the random target exists

A round's midpoint is one positive float between the two it is taken of. So whichever half `narrowed` keeps, its lower end is above the old
one, and the kernel's loop ends: `low` grows and never passes `+∞`. The random target is one positive float too, whose fraction is two
roundings from the exact one (`fraction_near`).
-/

namespace Targets.FiTopkToppSampling
open Lachesis Lachesis.Float

set_option maxRecDepth 4096

section
variable {x high mid : Nat}

/-- **The midpoint of two nonzero positive floats** is one positive float, at least the smaller, and at most the greater if that is no
larger than half the greatest. -/
theorem midpoint (hx : Pos x) (hh : Pos high) (h0 : 0 < x) (h0' : 0 < high) :
    ∃ m, (∀ v, Midpoint x high v ↔ v = m) ∧ Pos m ∧ min x high ≤ m ∧ (x ≤ high → high < 0x7F000000 → m ≤ high) := by
  have hs := fadd_pos x high
  have twice : ∀ {z}, Pos z → 0 < z → z < 0x7F000000 → fadd z z = z + 2 ^ 23 := fun {z} hz z0 fz => by
    unfold Pos at hz
    obtain ⟨n, q, e, r⟩ := fadd_num hz hz (by omega) (by omega)
    exact Option.some.inj (r.symm.trans (round_exact (.inr (by omega)) (by omega) (by rw [e, real_double (by omega) (by omega)]; ring) _))
  have ge : min (min x high + 2 ^ 23) 0x7F800000 ≤ fadd x high := by
    rcases Nat.lt_or_ge (min x high) 0x7F000000 with h | h
    · have p : Pos (min x high) := by unfold Pos at *; omega
      have := fadd_mono p p hx hh (min_le_left ..) (min_le_right ..)
      rw [twice p (by omega) h] at this; omega
    · have := fadd_mono (.inr (by omega)) (.inr (by omega)) hx hh (h.trans (min_le_left ..)) (h.trans (min_le_right ..))
      rw [← (fadd_iff (w := 0x7F800000) (.inr (by omega)) (.inr (by omega)) false).mp (by decide +kernel)] at this
      omega
  have big : 2 ^ 24 ≤ fadd x high := by unfold Pos at hx hh; omega
  refine ⟨if fadd x high = 0x7F800000 then fadd x high else fadd x high - 2 ^ 23, fun v => ⟨?_, fun h => ?_⟩, ?_, ?_, fun le lt => ?_⟩
  · rintro ⟨s, ⟨_, h1⟩, _, h2⟩
    rw [(fadd_iff hx hh _).mp h1] at h2
    exact (half_val hs big).mp h2
  · exact ⟨_, ⟨true, (fadd_iff hx hh _).mpr rfl⟩, true, (half_val hs big).mpr h⟩
  · unfold Pos at *; split_ifs <;> omega
  · have := hx.le; have := hh.le; have := hs.le; split_ifs <;> omega
  · have := fadd_mono hx hh hh hh le le_rfl
    rw [twice hh h0' lt] at this; split_ifs <;> omega

theorem midpoint_pos (hx : Pos x) (hh : Pos high) (h0 : 0 < x) (h0' : 0 < high) (h : Midpoint x high mid) : Pos mid := by
  obtain ⟨m, only, pm, -⟩ := midpoint hx hh h0 h0'; exact (only _).mp h ▸ pm

/-- The kernel's midpoint, whose sum and product keep subnormals. -/
theorem midpoint_of_gives {s : Nat} (h : (AluOp.flt .add f32 1 .rn false false).gives [x, high] s = true)
    (h' : (AluOp.flt .mul f32 1 .rn false false).gives [s, 0x3F000000] mid = true) : Midpoint x high mid :=
  ⟨s, ⟨false, h⟩, false, h'⟩

/-- **The interval narrows**: after a token above `low` is drawn and rejected, both new ends are positive floats and the
lower one is above `low`. -/
theorem narrowed_above {P : Nat → Nat} {n k p low m m' : Nat} (hl : Pos low) (hh : Pos high) (hlh : Less low high = true)
    (hx : x < 2 ^ 32) (hlx : Less low x = true) (hm : Midpoint x high mid) :
    let r := narrowed P n k p x high m mid m'
    Pos r.1 ∧ Pos r.2.1 ∧ low < r.1 := by
  obtain ⟨hx, hlx⟩ := less_pos hl hx hlx
  have hlh := (less_iff hl hh).mp hlh
  obtain ⟨m, hm', hp, hge, -⟩ := midpoint hx hh (by omega) (by omega)
  cases (hm' mid).mp hm
  unfold narrowed
  dsimp only
  split
  · exact ⟨hx, hp, hlx⟩
  · exact ⟨hp, hh, by dsimp only; omega⟩

end

/-! ## The random target -/

/-- The random fraction a 32-bit number stands for. -/
noncomputable def fraction (r : Nat) : ℝ := (r + 1 / 2) / 2 ^ 32

/-- It lies strictly between 0 and 1. -/
theorem fraction_unit {r : Nat} (h : r < 2 ^ 32) : 0 < fraction r ∧ fraction r < 1 := by
  have : (r : ℝ) + 1 ≤ 2 ^ 32 := by exact_mod_cast h
  exact ⟨by unfold fraction; positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩

/-- **The kernel's random fraction** is one positive float, two roundings from the exact one at most. -/
theorem fraction_near (t : Nat) : ∃ s, (Pos s ∧ s < 0x7F800000 ∧ Off 2 (real s) (fraction (t % 2 ^ 32))) ∧ ∀ x r,
    (AluOp.fcvt (.int 32 false) f32 1 1 .rn false false false).gives [t] x = true →
      ((x = 0 ∨ 0x3F800000 ≤ x) ∧ x < 0x7F800000) ∧ (Rounded .fma [x, 0x2F800000, 0x2F000000] r → r = s) := by
  generalize ht : t % 2 ^ 32 = k
  have hk : (k : ℝ) ≤ 2 ^ 32 := by exact_mod_cast (show k ≤ 2 ^ 32 by omega)
  -- the number as a float
  obtain ⟨x, -, px, same⟩ := round_pos k 0
  rw [zpow_zero, mul_one] at same
  have rx := same (by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · simp
    · exact .inr (le_trans (by norm_num) (show (1 : ℝ) ≤ k by exact_mod_cast h)))
  have cvt : ∀ x', (AluOp.fcvt (.int 32 false) f32 1 1 .rn false false false).gives [t] x' = true → x' = x := fun x' h => by
    have hc : CvtSrc.ex false (.int 32 false) t = .num false k 1 0 := by
      simp only [CvtSrc.ex, ht, Bool.false_eq_true, ↓reduceIte, Int.natAbs_natCast]; congr 1
    have hl : (AluOp.fcvt (.int 32 false) f32 1 1 .rn false false false).lanes [t] = some (f32, [some x]) := by
      rw [← rx, ← hc]; simp [AluOp.lanes, cvtFtz, List.range_one, CvtSrc.bits]
    simp only [AluOp.gives, AluOp.unspec, AluOp.apply, hl] at h; simpa using h
  obtain ⟨fx, near⟩ := round_near (n := k) (q := 0) (by rw [zpow_zero, mul_one]; exact hk.trans (by norm_num)) rx
  rw [zpow_zero, mul_one] at near
  have near : Off 1 (real x) k := near.resolve_left fun ⟨_, h, h'⟩ => by
    have : (1 : ℝ) ≤ k := by exact_mod_cast Nat.cast_pos.mp h
    norm_num at h'; linarith
  have whole : x = 0 ∨ 0x3F800000 ≤ x := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · exact .inl (Nat.le_zero.mp (round_le (by simp) rx (round_exact (n := 0) (q := 0) .zero (by omega) (by simp [real_zero]) false)))
    · exact .inr (round_le (by simpa using mod_cast h) (round_exact (n := 1) (q := 0) (.inr (by omega)) (by omega) (by simp [real_one]) false) rx)
  -- scaled, and half a unit added
  obtain ⟨n, q, hn, hx, -⟩ := real_num px fx
  have e1 := ex_normal (w := 0x2F800000) (by omega) (by omega)
  have e2 := ex_normal (w := 0x2F000000) (by omega) (by omega)
  obtain ⟨j, e, sum, he⟩ := add_num (n * 2 ^ 23) (2 ^ 23) (q + -55) (-56)
  have he : (j : ℝ) * 2 ^ e = real x / 2 ^ 32 + 1 / 2 ^ 33 := by
    rw [he, zpow_add₀ two_ne_zero, ← hx]; push_cast; norm_num; ring
  have x0 := real_nonneg fx
  have x1 : real x ≤ 2 ^ 33 := near.1.trans (by unfold base; linarith)
  obtain ⟨s, rs, ps, same⟩ := round_pos j e
  have same := same (.inr (by rw [he]; norm_num; linarith))
  obtain ⟨fs, near'⟩ := round_near (by rw [he]; norm_num at *; linarith) same
  rw [he] at near'
  refine ⟨s, ⟨ps, fs, Off.trans (N := 1) (M := 1) (near'.resolve_left fun ⟨_, _, h⟩ => by norm_num at h; linarith) ?_⟩, fun x' r h => ?_⟩
  · have := (near.mul (show (0 : ℝ) ≤ 1 / 2 ^ 32 by positivity)).add (Off.refl (1 / 2 ^ 33) (by positivity))
    convert this using 1
    · ring
    · unfold fraction; ring
  · cases cvt x' h
    exact ⟨⟨whole, fx⟩, fun ⟨ftz, h'⟩ => (gives_iff (e := .num false j 1 e)
      (by simp only [List.map_cons, List.map_nil, Arith.eval, hn, e1, e2, ← sum]; rfl) (by cases ftz <;> assumption)).mp h'⟩

/-- **The kernel scales, then adds, and rounds once**: a whole number's float times `2 ^ -32` is exact, so the two steps give what one
fused step gives. -/
theorem fused_of_split {x p r : Nat} {ftz : Bool} (hx : x = 0 ∨ 0x3F800000 ≤ x) (fx : x < 0x7F800000)
    (h : (AluOp.flt .mul f32 1 .rn ftz false).gives [x, 0x2F800000] p = true)
    (h' : (AluOp.flt .add f32 1 .rn ftz false).gives [p, 0x2F000000] r = true) :
    (AluOp.flt .fma f32 1 .rn ftz false).gives [x, 0x2F800000, 0x2F000000] r = true := by
  obtain ⟨n, q, hn, e, -⟩ := real_num (x := x) (by unfold Pos; omega) fx
  have e1 := ex_normal (w := 0x2F800000) (by omega) (by omega)
  have e2 := ex_normal (w := 0x2F000000) (by omega) (by omega)
  have half : real 0x2F000000 = 1 / 2 ^ 33 := by rw [real_normal (by omega) (by omega)]; norm_num
  obtain ⟨z, pz, fz, ez⟩ : ∃ z, Pos z ∧ z < 0x7F800000 ∧ real z = real x / 2 ^ 32 := by
    rcases hx with rfl | hx
    · exact ⟨0, .zero, by omega, by simp [real_zero]⟩
    · refine ⟨x - 2 ^ 28, .inr (by omega), by omega, ?_⟩
      rw [real_normal (by omega) (by omega), real_normal (by omega) fx, show (x - 2 ^ 28) % 2 ^ 23 = x % 2 ^ 23 by omega,
        show (((x - 2 ^ 28) / 2 ^ 23 : Nat) : ℤ) - 150 = ((x / 2 ^ 23 : Nat) : ℤ) - 150 - 32 by omega, zpow_sub₀ two_ne_zero, mul_div_assoc]
      norm_num
  cases (gives_iff (e := .num false (n * 2 ^ 23) 1 (q + -55)) (by simp only [List.map_cons, List.map_nil, Arith.eval, hn, e1]; rfl)
    (round_exact pz fz (by rw [ez, ← e, zpow_add₀ two_ne_zero]; push_cast; norm_num; ring) ftz)).mp h
  have h' := (fadd_iff pz (.inr (by omega)) ftz).mp h'
  obtain ⟨j, i, sum, hj⟩ := add_num (n * 2 ^ 23) (2 ^ 23) (q + -55) (-56)
  obtain ⟨k, l, hk, one⟩ := fadd_num pz (y := 0x2F000000) (.inr (by omega)) fz (by omega)
  have same : (j : ℝ) * 2 ^ i = k * 2 ^ l := by
    rw [hj, hk, half, ez, ← e, zpow_add₀ two_ne_zero]; push_cast; norm_num; ring
  obtain ⟨v, a, -, b⟩ := round_pos j i
  have b := b (.inr (by rw [same, hk, half]; have := real_nonneg fz; norm_num; linarith))
  obtain rfl : v = fadd p 0x2F000000 := (round_le same.le b one).antisymm (round_le same.ge one b)
  exact (gives_iff (e := .num false j 1 i) (by simp only [List.map_cons, List.map_nil, Arith.eval, hn, e1, e2, ← sum]; rfl)
    (by cases ftz <;> assumption)).mpr h'

/-- `u = q · r` as `Target` has it, a subnormal product taken as 0, as the kernel's is. -/
def Aim (n q u : Nat) : Prop := ∃ x r, (AluOp.fcvt (.int 32 false) f32 1 1 .rn false false false).gives [n] x = true ∧
  Rounded .fma [x, 0x2F800000, 0x2F000000] r ∧ (AluOp.flt .mul f32 1 .rn true false).gives [q, r] u = true

theorem Aim.target {n q u : Nat} : Aim n q u → Target n q u := fun ⟨x, r, h, h', h''⟩ => ⟨x, r, h, h', true, h''⟩

/-- **The kernel's random target**, from a positive weight `q`: one positive float. -/
theorem target_of_gives (n : Nat) {q : Nat} (hq : Pos q) : ∃ g, (Pos g ∧ ∀ u, Aim n q u ↔ u = g) ∧
    ∀ x p r u, (AluOp.fcvt (.int 32 false) f32 1 1 .rn false false false).gives [n] x = true →
      (AluOp.flt .mul f32 1 .rn true false).gives [x, 0x2F800000] p = true →
      (AluOp.flt .add f32 1 .rn true false).gives [p, 0x2F000000] r = true →
      (AluOp.flt .mul f32 1 .rn true false).gives [q, r] u = true → u = g := by
  obtain ⟨s, ⟨hs, hf, near⟩, one⟩ := fraction_near n
  obtain ⟨m, p, hm, e, -⟩ := real_num hs hf
  have m0 : m ≠ 0 := by
    rintro rfl
    have := (fraction_unit (Nat.mod_lt n (by omega : 0 < 2 ^ 32))).1.trans_le near.2
    rw [← e] at this; simp at this
  obtain ⟨g, hg, only⟩ : ∃ g, Pos g ∧ ∀ u, (AluOp.flt .mul f32 1 .rn true false).gives [q, s] u = true ↔ u = g := by
    rcases hq.le.eq_or_lt with rfl | fq
    · exact ⟨0x7F800000, .inr (by omega), fun u => gives_iff (e := .inf false) (by
        simp only [List.map_cons, List.map_nil, Arith.eval, ex_inf, hm, Ex.mul, ite_eq_right m0]; rfl) rfl⟩
    · obtain ⟨n, i, hn, -⟩ := real_num hq fq
      obtain ⟨g, r, pg, -⟩ := round_pos (n * m) (i + p)
      exact ⟨g, pg, fun u => gives_iff (by simp only [List.map_cons, List.map_nil, Arith.eval, hn, hm]; rfl) r⟩
  obtain ⟨x, h1⟩ := AluOp.gives_total (.fcvt (.int 32 false) f32 1 1 .rn false false false) (by decide) [n]
  obtain ⟨r, h2⟩ := AluOp.gives_total (.flt .fma f32 1 .rn true false) (by decide) [x, 0x2F800000, 0x2F000000]
  cases (one x r h1).2 ⟨_, h2⟩
  refine ⟨g, ⟨hg, fun u => ⟨fun ⟨x, r, h, h', h''⟩ => ?_, fun e => ⟨x, s, h1, ⟨true, h2⟩, (only u).mpr e⟩⟩⟩, fun x p r u h1 h2 h2' h3 => by
    obtain ⟨⟨w, f⟩, one⟩ := one x r h1
    cases one ⟨_, fused_of_split w f h2 h2'⟩; exact (only u).mp h3⟩
  cases (one x r h).2 h'; exact (only u).mp h''

end Targets.FiTopkToppSampling
