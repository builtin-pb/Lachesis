import Tools.Walk
import Tools.ApproxCheck
import Tools.ApproxMono
import Model.Syntax
import Mathlib.Tactic.IntervalCases

/-!
# Decided programs for the approximate `.f32` instructions

Each of the narrowed instructions `ex2`, `rcp`, `lg2`, `div`, `sqrt`, `rsqrt` and `tanh` decided on
both sides: a result PTX's bound admits, and — for `ex2` — a program where every admitted result keeps an assertion true
and the value that would break it is refused; for `tanh`, results outside its bound refused. The safe side rests on one
proved fact about the model's rounding (`roundMono_f32`, `Tools/ApproxMono.lean`), not a hypothesis. The litmus values
the production kernels studied and the hardware records give are decided too, and one floating-point atomic add whose
exact result is a NaN.
-/

namespace Lachesis.Tests.Approx

open Lachesis.Float Lachesis.ApproxCheck

/-- `setp.lt.f32 p, a, b`: the model's comparison of exact values (`Ex.cmp`, `Rel` less: S:7847–7935). -/
def ltF32 (a b : Nat) : Bool := (⟨true, false, false, false⟩ : Rel).holds ((f32.ex false a).cmp (f32.ex false b))

/-! ## The ex2 assertion program, both ways

    mov.b32 %f1, 0x3f000000;          // 0.5
    ex2.approx.f32 %f2, %f1;          // 2^0.5 = √2: correctly rounded 0x3fb504f3
    setp.lt.f32 %p1, %f2, T;          // the assertion %p1
-/

/-- An enclosure of √2: 0x3fb504f3's value below it, and a rational above it but below the midpoint to 0x3fb504f4. -/
def lo2 : ℚ := 11863283 / 2 ^ 23
def hi2 : ℚ := 47453133 / 2 ^ 25

/-- **Bad** with `T = 0x3fb504f4` (one step above √2's rounding): a result two steps up, which PTX's bound admits, makes
the assertion false — exhibited, unconditional. -/
theorem ex2_bad : ∃ r, Holds .ex2 false [0x3f000000] r ∧ ltF32 r 0x3fb504f4 = false :=
  ⟨0x3fb504f5, ex2Check_sound (lo := lo2) (hi := hi2) (by native_decide), by native_decide⟩

/-- With a monotone rounding, the correctly rounded value `Rounds` names is the one an enclosure's ends round to. -/
theorem rounds_ord {f : Fmt} (hm : RoundMono f) {y : ℝ} {c c₀ : Nat} {lo hi : ℚ} (hlo : (lo : ℝ) ≤ y)
    (hhi : y ≤ hi) (h1 : f.round .rn false false (ofRat lo) = some c₀)
    (h2 : f.round .rn false false (ofRat hi) = some c₀) (hr : Rounds f y c) : f.ord c = f.ord c₀ := by
  obtain ⟨a, b, ha, hb, hca, hcb⟩ := hr
  apply le_antisymm
  · exact hm a hi c c₀ (by exact_mod_cast ha.trans hhi) hca h2
  · exact hm lo b c₀ c (by exact_mod_cast hlo.trans hb) h1 hcb

/-- **Safe** with `T = 0x3fb504f6` (three steps up): every admitted result makes the assertion true. Rests on the proved
`roundMono_f32`, no hypothesis. -/
theorem ex2_safe (r : Nat) (h : Holds .ex2 false [0x3f000000] r) :
    ltF32 r 0x3fb504f6 = true := by
  obtain ⟨hr, h⟩ := h
  have hf : (f32.ex false 0x3f000000).finNZ = true := by native_decide
  simp only [List.map_cons, List.map_nil, special_ex2 hf] at h
  obtain ⟨r', hfl, h⟩ := h
  obtain ⟨_, z, c, hz, hc, hk⟩ := h ⟨2, 0, 0⟩ (by simp [Fn.bound])
  dsimp only at hk hz
  simp only [Fmt.flush, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hfl
  subst hfl
  simp only [zero_mul, add_zero, abs_nonpos_iff, sub_eq_zero] at hz
  subst hz
  set q := (f32.ex false 0x3f000000).toRat
  have h1 : ((lo2 : ℚ) : ℝ) ≤ (2 : ℝ) ^ (q : ℝ) := le_two_rpow (by norm_num [lo2]) (by native_decide)
  have h2 : (2 : ℝ) ^ (q : ℝ) ≤ ((hi2 : ℚ) : ℝ) := two_rpow_le (by norm_num [hi2]) (by native_decide)
  have ho := rounds_ord roundMono_f32 h1 h2 (c₀ := 0x3fb504f3) (by native_decide) (by native_decide) hc
  rw [ho] at hk
  have hord : f32.ord 0x3fb504f3 = 0x3fb504f3 := by native_decide
  have hsm : f32.signMaskNat = 2 ^ 31 := by native_decide
  rw [hord] at hk
  unfold Fmt.ord at hk
  rw [hsm] at hk
  rw [abs_le] at hk
  split_ifs at hk with hs
  · omega
  · have hlo : 0x3fb504f1 ≤ r' := by omega
    have hhi : r' ≤ 0x3fb504f5 := by omega
    interval_cases r' <;> native_decide

/-- The value three steps up, which makes the assertion false, is not a result PTX gives. -/
theorem ex2_outside : ¬ Holds .ex2 false [0x3f000000] 0x3fb504f6 := fun h => by
  have := ex2_safe _ h
  revert this
  native_decide

/-! ## Corner cases and the litmus tests' values -/

/-- A result exactly as a table gives it. -/
theorem holds_special {g : Fn} {ftz : Bool} {xs : List Nat} {r : Nat} {e : Ex} {c : Nat}
    (hr : r < 2 ^ 32) (hs : g.special (xs.map (f32.ex ftz)) = some e) (hc : f32.round .rn ftz false e = some c)
    (h : r = c) : Holds g ftz xs r := by
  refine ⟨hr, ?_⟩
  simp only [hs, hc]
  exact h

/-- `ex2.approx.f32` of −∞ is +0 (S:13433–13456). -/
theorem ex2_neg_inf : Holds .ex2 false [0xff800000] 0 :=
  holds_special (e := .num false 0 1 0) (by native_decide) (by native_decide) (by native_decide) rfl

/-- `litmus/numerics/approx-rcp-ftz-flushes-subnormal-input` (allowed, T549): `rcp.approx.ftz.f32` of 2^-127 is +∞
(the input flushed to +0, the table's +∞), `rcp.approx.f32` of it 2^127 (`0x7f000000`, exact). -/
theorem rcp_ftz_subnormal : Holds .rcp true [0x00400000] 0x7f800000 :=
  holds_special (e := .inf false) (by native_decide) (by native_decide) (by native_decide) rfl

theorem rcp_subnormal : Holds .rcp false [0x00400000] 0x7f000000 :=
  rcpCheck_sound (r' := 0x7f000000) (by native_decide)

/-- `rcp.approx.f32` of 3: 1/3 rounds to `0x3eaaaaab`; one step either way is admitted. -/
theorem rcp_three_up : Holds .rcp false [0x40400000] 0x3eaaaaac :=
  rcpCheck_sound (r' := 0x3eaaaaac) (by native_decide)

/-- A floating-point atomic `add` as the register computation the model already has (`AtomOp.alu`, `AluOp.flt` of
`.add` rounded to nearest even, S:27498; `.ftz` on `.global` without `.noftz`, S:27503–27507):
`litmus/memory/atom-add-f32-absorbing-two-ctas` (allowed, T1137): 2^24 + 1.0 is 2^24. -/
theorem atom_add_absorbs :
    AluOp.apply (.flt .add f32 1 .rn true false) [0x4b800000, 0x3f800000] = 0x4b800000 := by native_decide

/-- The computation the preserve arm selects: an `AluOp.flt` `.add` with no flush keeps a subnormal, the smallest
positive subnormal plus itself being the next one, `0x1 → 0x2`, for `.f16` and `.f64` (`.noftz` on the 16-bit floats,
S:27505–27507; `.f64` supports subnormals, S:11208–11209). The flush flag is written in here, so this decides `AluOp`,
not `Front.fltAtomFtz`'s choice of it, which programs decide: `Tests.Ins.flt_atomic_flush` (`.f32`, T903) and
`Tests.Ins.flt_atomic_keep` (`.f16x2`). -/
theorem atom_add_keeps_subnormal :
    AluOp.apply (.flt .add f16 1 .rn false false) [0x1, 0x1] = 0x2 ∧
    AluOp.apply (.flt .add f64 1 .rn false false) [0x1, 0x1] = 0x2 := by
  refine ⟨?_, ?_⟩ <;> native_decide

/-- A floating-point atomic `add` whose exact result is a NaN (+∞ + −∞): the atomic decodes to `AluOp.flt` (exact,
item 3), whose single-precision NaN word PTX leaves *unspecified* (S:11218–11221). So the one nonfinite corner is the
NaN's bits (not the whole value): the model writes its single canonical `AluOp` NaN where PTX — and a register add
(`AluOp.unspec`, D-FL) — admits any NaN of the format, a *looser* corner (the model admits fewer NaN words than PTX);
for a `.f64` add, whose NaN operand's payload PTX keeps (S:11216–11218), the corner goes both ways. No litmus verdict
and no kernel claim reads the bits, and no `.f64` atomic `add` appears in the kernels or litmus tests. -/
theorem atom_add_nan :
    (f32.model (AluOp.apply (.flt .add f32 1 .rn true false) [0x7f800000, 0xff800000])).isNaN = true := by
  native_decide

/-- `litmus/numerics/approx-sqrt-rsqrt-ftz-flush-subnormal-input` (allowed, T549): of 2^-149, `sqrt.approx.f32` gives
`0x1a3504f3` and `rsqrt.approx.f32` `0x64b504f2`, inside 2^-23 and 2^-22.9 relative; the `.ftz` forms +0 and +∞ (the
input flushed, the tables' rows). -/
def zs : ℚ := (f32.ex false 0x1a3504f3).toRat
def zr : ℚ := (f32.ex false 0x64b504f3).toRat

theorem sqrt_subnormal : Holds .sqrt false [0x00000001] 0x1a3504f3 :=
  sqrtCheck_sound (lo := zs) (hi := zs * (1 + 1 / 2 ^ 25)) (r' := 0x1a3504f3) (by native_decide)

theorem rsqrt_subnormal : Holds .rsqrt false [0x00000001] 0x64b504f2 :=
  rsqrtCheck_sound (lo := zr) (hi := zr * (1 + 1 / 2 ^ 25)) (r' := 0x64b504f2) (by native_decide)

theorem sqrt_ftz_subnormal : Holds .sqrt true [0x00000001] 0 :=
  holds_special (e := .num false 0 1 0) (by native_decide) (by native_decide) (by native_decide) rfl

theorem rsqrt_ftz_subnormal : Holds .rsqrt true [0x00000001] 0x7f800000 :=
  holds_special (e := .inf false) (by native_decide) (by native_decide) (by native_decide) rfl

/-- `sqrt`, `rsqrt` and `lg2.approx.f32` on −1 and −2⁻¹⁴⁹ give exactly the NaNs
(S:12893–12895, S:13006–13008, S:13357–13359, S:11218–11219). -/
theorem negative_nan (g : Fn) (hg : g = .sqrt ∨ g = .rsqrt ∨ g = .lg2)
    (x : Nat) (hx : x = 0xbf800000 ∨ x = 0x80000001) (r : Nat) :
    Holds g false [x] r ↔ r < 2 ^ 32 ∧ (f32.model r).isNaN = true := by
  have ht : g.special [f32.ex false x] = some (.nan false) := by
    rcases hg with rfl | rfl | rfl <;> rcases hx with rfl | rfl <;> decide +kernel
  simp only [Holds, List.map_cons, List.map_nil, ht, Fmt.round]
  rfl

/-- `.ftz` reads −2⁻¹⁴⁹ as −0 before applying the tables (S:12939, S:13035, S:13387). -/
theorem negative_flush :
    Holds .sqrt true [0x80000001] 0x80000000 ∧ Holds .rsqrt true [0x80000001] 0xff800000 ∧
    Holds .lg2 true [0x80000001] 0xff800000 :=
  ⟨checkApproxGives_true (by decide +kernel), checkApproxGives_true (by decide +kernel),
    checkApproxGives_true (by decide +kernel)⟩

#print axioms negative_nan
#print axioms negative_flush

/-! ## Decided values on kernel-like inputs (the series check, any finite input) -/

/-- `ex2.approx.ftz.f32` of −3.7 (`0xc06ccccd`): `2^-3.7` rounds to `1033737764`; two steps either side are admitted. -/
theorem ex2_ftz_neg37_up : Holds .ex2 true [0xc06ccccd] (1033737764 + 2) :=
  ex2SeriesCheck_sound (r' := 1033737764 + 2) (by native_decide)

theorem ex2_ftz_neg37_down : Holds .ex2 true [0xc06ccccd] (1033737764 - 2) :=
  ex2SeriesCheck_sound (r' := 1033737764 - 2) (by native_decide)

/-- `ex2.approx.f32` of `log2 e` as an `.f32` (`0x3fb8aa3b`): `e` rounds to `0x402df854`; two steps up admitted. -/
theorem ex2_log2e_up : Holds .ex2 false [0x3fb8aa3b] 0x402df856 :=
  ex2SeriesCheck_sound (r' := 0x402df856) (by native_decide)

/-- `ex2.approx.ftz.f32` of −144: `2^-144` is subnormal (bits 32), flushed to +0 under `.ftz`. -/
theorem ex2_ftz_neg144 : Holds .ex2 true [0xc3100000] 0 :=
  ex2SeriesCheck_sound (r' := 32) (by native_decide)

/-- A rescaling from a finite centre near −10³⁰. Zero passes the proved check and the third
positive subnormal is outside its two-step window. -/
theorem ex2_underflow : Holds .ex2 false [0xf149f2ca] 0 ∧ ex2SeriesCheck false 0xf149f2ca 3 3 = false :=
  ⟨ex2SeriesCheck_sound (r' := 0) (by native_decide), by native_decide⟩

/-- In the upper tail the bracket rounds to positive infinity. -/
theorem ex2_overflow : Holds .ex2 false [0x7149f2ca] 0x7f800000 ∧
    ex2SeriesCheck false 0x7149f2ca 0x7f7ffffd 0x7f7ffffd = false :=
  ⟨ex2SeriesCheck_sound (r' := 0x7f800000) (by native_decide), by native_decide⟩

/-- The exact result lies just above the midpoint between 0x3de7b578 and 0x3de7b579.
Two steps above the latter passes the check, three steps below it fails. -/
theorem ex2_midpoint :
    Holds .ex2 false [0xc0493485] 0x3de7b57b ∧
    ex2SeriesCheck false 0xc0493485 0x3de7b576 0x3de7b576 = false :=
  ⟨ex2SeriesCheck_sound (r' := 0x3de7b57b) (by decide +kernel), by decide +kernel⟩

/-- Division by a NaN proposes a NaN without closing the search. -/
theorem div_nan_open :
    let choices := approxChoices (.div false) false [0x3f800000, 0x7fc00000] []
    choices.1.map Subtype.val = [f32.canon] ∧ choices.2 = true := by decide +kernel

#print axioms ex2_midpoint
#print axioms div_nan_open

-- The walk used to construct an enormous power for a softmax underflow, then find no
-- proposal near a rounding midpoint or for division by a NaN (an open result).
#eval show IO Unit from do
  let launch : Front.KLaunch :=
    { grid := (1,1,1), block := (1,1,1), dyn := 0, arch := 103,
      args := [], allocs := [], leader := fun _ _ _ => 0, policy := fun _ => false }
  let kernel := ".version 9.0
.target sm_103a
.address_size 64
.visible .entry k()
{
.reg .f32 %f;
ex2.approx.f32 %f, 0fF149F2CA;
ex2.approx.f32 %f, 0fC0493485;
div.approx.f32 %f, 0f3F800000, 0f7FC00000;
ret;
}
"
  unless ← Walk.walk kernel launch do
    throw (IO.userError "approximation walk failed")

/-- `ex2.approx.f32` of 128: `2^128` rounds to +∞; the largest finite value, one step below, is admitted too (the
steps' order puts each infinity next to the largest finite value). -/
theorem ex2_128_maxfin : Holds .ex2 false [0x43000000] 0x7f7fffff :=
  ex2SeriesCheck_sound (r' := 0x7f7fffff) (by native_decide)

/-- `lg2.approx.ftz.f32` of `1 + 2^-23` (`0x3f800001`): `log2` of it is about `1.72·10^-7`, and +0 lies within PTX's
absolute `2^-22`, so +0 is a result PTX gives (the hardware's large step errors near 1, T908). -/
theorem lg2_near_one_zero : Holds .lg2 true [0x3f800001] 0 :=
  lg2Check_sound (lo := 17 / 10 ^ 8) (hi := 7 / 4 / 10 ^ 7) (r' := 0) (by native_decide)

/-- `div.full.f32` of 1 by 3 gives `0x3eaaaaad`, two steps above `1/3`'s rounding. -/
theorem div_full_third_up : Holds (.div true) false [0x3f800000, 0x40400000] 0x3eaaaaad :=
  divCheck_sound (r' := 0x3eaaaaad) (by native_decide)

/-- "The maximum ulp error is 2" counts steps of the encoding (D-ULP): `1.0 / 1.0` may be `1 + 2^-22` and `1 − 2^-23`,
two steps up and down, but not `1 − 2^-22`, two ulps of 1 down and four steps. -/
theorem ulp_below_one :
    Holds (.div false) false [0x3f800000, 0x3f800000] 0x3f800002 ∧
    Holds (.div false) false [0x3f800000, 0x3f800000] 0x3f7ffffe ∧
    ¬ Holds (.div false) false [0x3f800000, 0x3f800000] 0x3f7ffffc := by
  refine ⟨divCheck_sound (r' := 0x3f800002) (by native_decide), divCheck_sound (r' := 0x3f7ffffe) (by native_decide), ?_⟩
  rintro ⟨-, h⟩
  have hs : (Fn.div false).special ([0x3f800000, 0x3f800000].map (f32.ex false)) = none := by native_decide
  simp only [hs] at h
  have hb : (Fn.div false).bound ([0x3f800000, 0x3f800000].map (f32.ex false)) = some ⟨2, 0, 0⟩ := by
    simp only [List.map_cons, List.map_nil, Fn.bound]
    rw [if_pos]; native_decide
  obtain ⟨r', hf, h⟩ := h
  obtain ⟨-, z, c, hz, hc, hk⟩ := h _ hb
  have h1 : (f32.ex false 0x3f800000).toRat = 1 := by native_decide
  simp only [List.map_cons, List.map_nil, h1, Fn.real, Rat.cast_one, div_one, abs_one, mul_one, add_zero,
    abs_nonpos_iff, sub_eq_zero] at hz
  subst hz
  have ho := rounds_ord roundMono_f32 (lo := 1) (hi := 1) (c₀ := 0x3f800000) (by norm_num) (by norm_num)
    (by native_decide) (by native_decide) hc
  simp only [Fmt.flush, Bool.false_eq_true, ↓reduceIte] at hf
  subst hf
  rw [ho, show f32.ord 0x3f800000 = 0x3f800000 by native_decide, show f32.ord 0x3f7ffffc = 0x3f7ffffc by native_decide] at hk
  norm_num at hk

/-- No flush gives the least subnormal. -/
theorem flush_normal (r : Nat) : f32.flush true r ≠ 1 := by
  intro h
  simp only [Fmt.flush, ↓reduceIte] at h
  cases hr : f32.round .rn true false (f32.ex false r) with
  | none =>
    simp only [hr, Option.getD_none] at h
    subst h
    exact absurd hr (by native_decide)
  | some c =>
    simp only [hr, Option.getD_some] at h
    subst h
    revert hr
    cases f32.ex false r with
    | nan c => cases c <;> native_decide
    | inf neg => cases neg <;> native_decide
    | num neg n d q =>
      have hb : (if n = 0 then 0 else f32.mag .rn neg true n d q) = 0 ∨
          2 ^ 23 ≤ (if n = 0 then 0 else f32.mag .rn neg true n d q) := by
        split
        · exact .inl rfl
        · simp only [Fmt.mag, show f32.fracWidth = 23 from rfl, Bool.true_and, decide_eq_true_eq]
          split_ifs <;> omega
      simp only [Fmt.round, show f32.low = 0 from rfl, pow_zero, mul_one, Option.map_id']
      generalize (if n = 0 then 0 else f32.mag .rn neg true n d q) = b at hb ⊢
      split
      · rw [show f32.sign neg = if neg then 2 ^ 31 else 0 from rfl]
        intro h
        have := Option.some.inj h
        split at this <;> omega
      · cases neg <;> native_decide

/-- `.ftz` flushes the result where PTX bounds none (S:12246–12248): 1 by an infinity gives any number `div.full.ftz.f32`
can return, and no subnormal. -/
theorem div_full_unbounded_ftz :
    Holds (.div true) true [0x3f800000, 0x7f800000] 0 ∧ Holds (.div true) false [0x3f800000, 0x7f800000] 1 ∧
    ¬ Holds (.div true) true [0x3f800000, 0x7f800000] 1 := by
  have hn (z : Bool) : (f32.ex z 0x7f800000).finNZ = false := by cases z <;> native_decide
  refine ⟨⟨by decide, 0, by native_decide, by simp [Fn.bound, hn]⟩, ⟨by decide, 1, by native_decide, by simp [Fn.bound, hn]⟩, ?_⟩
  rintro ⟨-, r', hf, -⟩
  exact flush_normal r' (by simpa using hf)

/-- `div.approx.f32` by more than `2^126` (S:12213–12215), and by the least such divisor (`0x7e800001`): 1 gives +0, not
the quotient (`2^-127`, `0x007fffff`); −1 gives −0, and so does 1 by a divisor below −2^126; an infinity gives a NaN, not itself, and so does a NaN, not a
zero. -/
theorem div_approx_large :
    Holds (.div false) false [0x3f800000, 0x7f000000] 0 ∧ ¬ Holds (.div false) false [0x3f800000, 0x7f000000] 0x00400000 ∧
    Holds (.div false) false [0x3f800000, 0x7e800001] 0 ∧ ¬ Holds (.div false) false [0x3f800000, 0x7e800001] 0x007fffff ∧
    Holds (.div false) false [0xbf800000, 0x7f000000] 0x80000000 ∧ ¬ Holds (.div false) false [0xbf800000, 0x7f000000] 0 ∧
    Holds (.div false) false [0x3f800000, 0xff000000] 0x80000000 ∧ ¬ Holds (.div false) false [0x3f800000, 0xff000000] 0 ∧
    Holds (.div false) false [0x7f800000, 0x7f000000] 0x7fc00000 ∧
    ¬ Holds (.div false) false [0x7f800000, 0x7f000000] 0x7f800000 ∧
    Holds (.div false) false [0x7fc00000, 0x7f000000] 0x7fc00000 ∧ ¬ Holds (.div false) false [0x7fc00000, 0x7f000000] 0 :=
  ⟨checkApproxGives_true (by native_decide), checkApproxGives_false (by native_decide),
   checkApproxGives_true (by native_decide), checkApproxGives_false (by native_decide),
   checkApproxGives_true (by native_decide), checkApproxGives_false (by native_decide),
   checkApproxGives_true (by native_decide), checkApproxGives_false (by native_decide),
   checkApproxGives_true (by native_decide), checkApproxGives_false (by native_decide),
   checkApproxGives_true (by native_decide), checkApproxGives_false (by native_decide)⟩

/-- By `2^126` itself 1 keeps its quotient `2^-126`, and `div.full.f32` by `2^127` keeps `2^-127`. -/
theorem div_bounded_large :
    Holds (.div false) false [0x3f800000, 0x7e800000] 0x00800000 ∧
    Holds (.div true) false [0x3f800000, 0x7f000000] 0x00400000 :=
  ⟨divCheck_sound (r' := 0x00800000) (by native_decide), divCheck_sound (r' := 0x00400000) (by native_decide)⟩

/-! ## `tanh.approx.f32`: within 2^-11 relative (S:13540–13542), its corner table exact (S:13514–13538)

Each plausible wrong reading fails one program: the result exact or within a few steps (`tanh_one_in`); the error
absolute, or relative to the source (`tanh_one_out`, `tanh_small_rel_out`); the result clamped to `[−1, 1]`
(`tanh_hundred_above`); a subnormal source or result flushed (`tanh_subnormal`, `tanh_subnormal_not_flushed`); the
corners within the bound, unsigned zeros, or one NaN (`tanh_corners`). -/

/-- `tanh.approx.f32` of bits `x` gives `r`, by the check at the search's exponents (`tanhIv`). -/
theorem tanh_gives {x r : Nat}
    (h : tanhCheck false x (tanhIv (f32.ex false x).toRat).1 (tanhIv (f32.ex false x).toRat).2 r r = true) :
    Holds .tanh false [x] r :=
  tanhCheck_sound h

/-- `tanh.approx.f32` of bits `x` refuses `r` ordered outside the roundings of `lo − |lo|/2^11` and `hi + |hi|/2^11`,
which bound every value within 2^-11 relative of a `tanh x` in `[lo, hi]` (`tanhEncl`), the model's rounding being
monotone (`roundMono_f32`). -/
def tanhOutside (x : Nat) (a b : ℚ) (r : Nat) : Bool :=
  let q := (f32.ex false x).toRat
  let e := tanhEncl q a b
  match f32.round .rn false false (ofRat (e.1 - |e.1| / 2 ^ 11)),
    f32.round .rn false false (ofRat (e.2 + |e.2| / 2 ^ 11)) with
  | some cl, some ch =>
    (f32.ex false x).finNZ && tanhExps q a b && decide (f32.ord r < f32.ord cl ∨ f32.ord ch < f32.ord r)
  | _, _ => false

theorem tanhOutside_sound {x r : Nat} {a b : ℚ} (h : tanhOutside x a b r = true) : ¬ Holds .tanh false [x] r := by
  rintro ⟨-, hH⟩
  dsimp only [tanhOutside] at h
  split at h
  next cl ch hcl hch =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hf, he⟩, hout⟩ := h
    simp only [List.map_cons, List.map_nil, special_tanh hf] at hH
    obtain ⟨r', hfl, hH⟩ := hH
    obtain ⟨-, z, c, hz, ⟨a', b', ha', hb', hca, hcb⟩, hk⟩ := hH ⟨0, 0, tp (-11)⟩ (by simp [Fn.bound])
    simp only [Fmt.flush, Bool.false_eq_true, ↓reduceIte] at hfl
    subst hfl
    obtain ⟨t1, t2⟩ := tanhEncl_sound he
    simp only [Fn.real, tp_neg11, zero_add] at hz
    set y := Real.tanh ((f32.ex false x).toRat : ℝ)
    set L := (tanhEncl (f32.ex false x).toRat a b).1
    set H := (tanhEncl (f32.ex false x).toRat a b).2
    obtain ⟨hz1, hz2⟩ := abs_le.1 hz
    have hL := abs_sub_abs_le_abs_sub y L
    have hH' := abs_sub_abs_le_abs_sub y H
    rw [abs_of_nonneg (show (0 : ℝ) ≤ y - L by linarith)] at hL
    rw [abs_of_nonpos (show y - (H : ℝ) ≤ 0 by linarith)] at hH'
    push_cast at hz1 hz2
    have hlo : ((L - |L| / 2 ^ 11 : ℚ) : ℝ) ≤ b' := by push_cast; linarith
    have hhi : (a' : ℝ) ≤ ((H + |H| / 2 ^ 11 : ℚ) : ℝ) := by push_cast; linarith
    have o1 := roundMono_f32 _ _ _ _ (by exact_mod_cast hlo) hcl hcb
    have o2 := roundMono_f32 _ _ _ _ (by exact_mod_cast hhi) hca hch
    have hk' := abs_nonpos_iff.1 hk
    omega
  next => simp at h

/-- Of 1.0: `tanh 1 ≈ 0.7615942` rounds to `0x3f42f7d6`; 6000 steps up, 0.96 of PTX's 2^-11 relative, is admitted;
6500 steps up, 1.04 of it, is not, though within 2^-11 of `tanh 1` absolute and of the source 1.0 relative. -/
theorem tanh_one_in : Holds .tanh false [0x3f800000] (0x3f42f7d6 + 6000) :=
  tanh_gives (by native_decide)

theorem tanh_one_out : ¬ Holds .tanh false [0x3f800000] (0x3f42f7d6 + 6500) :=
  tanhOutside_sound (a := (tanhIv 1).1) (b := (tanhIv 1).2) (by native_decide)

/-- Odd: of −1.0, the negation of `tanh_one_in`'s result. -/
theorem tanh_neg_one_in : Holds .tanh false [0xbf800000] (0xbf42f7d6 + 6000) :=
  tanh_gives (by native_decide)

/-- Relative, not absolute: of 2^-10, `1.25 · 2^-10` lies within 2^-11 of `tanh 2^-10 ≈ 2^-10` absolute but a quarter
away relative: refused. -/
theorem tanh_small_rel_out : ¬ Holds .tanh false [0x3a800000] 0x3aa00000 :=
  tanhOutside_sound (a := (tanhIv (1 / 2 ^ 10)).1) (b := (tanhIv (1 / 2 ^ 10)).2) (by native_decide)

/-- Of 100 (`tanh 100` within 2^-288 of 1): 1.0 is admitted, and so is `1 + 2^-12`, inside 2^-11 relative: PTX bounds
the error, not the range. -/
theorem tanh_hundred_above : Holds .tanh false [0x42c80000] 0x3f800000 ∧ Holds .tanh false [0x42c80000] 0x3f800800 :=
  ⟨tanh_gives (by native_decide), tanh_gives (by native_decide)⟩

/-- A subnormal source is read as itself (S:13542, no `.ftz`): of 2^-149, 2^-149 (its `tanh` rounded) is admitted, the
flushed +0 is not; of −2^-149, −2^-149. -/
theorem tanh_subnormal : Holds .tanh false [0x00000001] 0x00000001 ∧ Holds .tanh false [0x80000001] 0x80000001 :=
  ⟨tanh_gives (by native_decide), tanh_gives (by native_decide)⟩

theorem tanh_subnormal_not_flushed : ¬ Holds .tanh false [0x00000001] 0 :=
  tanhOutside_sound (a := (tanhIv (1 / 2 ^ 149)).1) (b := (tanhIv (1 / 2 ^ 149)).2) (by native_decide)

/-- The corner table, exact (S:13514–13538): +∞ gives 1.0, not the value one step below; −∞ gives −1.0; −0.0 gives
−0.0, not +0.0, and +0.0 gives +0.0, not −0.0; a NaN gives a NaN, any NaN (here one with the sign and a payload), not a
number. -/
theorem tanh_corners :
    Holds .tanh false [0x7f800000] 0x3f800000 ∧ ¬ Holds .tanh false [0x7f800000] 0x3f7fffff ∧
    Holds .tanh false [0xff800000] 0xbf800000 ∧
    Holds .tanh false [0x80000000] 0x80000000 ∧ ¬ Holds .tanh false [0x80000000] 0 ∧
    Holds .tanh false [0] 0 ∧ ¬ Holds .tanh false [0] 0x80000000 ∧
    Holds .tanh false [0x7fc00000] 0xffc00001 ∧ ¬ Holds .tanh false [0x7fc00000] 0 :=
  ⟨checkApproxGives_true (by native_decide), checkApproxGives_false (by native_decide),
   checkApproxGives_true (by native_decide), checkApproxGives_true (by native_decide),
   checkApproxGives_false (by native_decide), checkApproxGives_true (by native_decide),
   checkApproxGives_false (by native_decide), checkApproxGives_true (by native_decide),
   checkApproxGives_false (by native_decide)⟩

/-! ## The decided programs rest on no hypothesis -/

#print axioms ex2_safe
#print axioms ex2_outside
#print axioms rcp_ftz_subnormal
#print axioms div_full_third_up
#print axioms ulp_below_one
#print axioms div_approx_large
#print axioms div_bounded_large
#print axioms tanh_one_in
#print axioms tanh_one_out
#print axioms tanh_neg_one_in
#print axioms tanh_small_rel_out
#print axioms tanh_hundred_above
#print axioms tanh_subnormal
#print axioms tanh_subnormal_not_flushed
#print axioms tanh_corners

end Lachesis.Tests.Approx
