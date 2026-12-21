import Proofs.AdamW.Output.Formula
import Proofs.AdamW.Output.Round
import Proofs.Kit.Value.Round.Compare
import Mathlib.Data.Rat.Sqrt

/-!
# Error from the element's input values

Each expression has its exact value, an error radius, and the inequalities needed for its operation. A consumer adds the input flush allowance before propagating errors. The multiplication estimate keeps the two input magnitudes. Division uses a lower bound on the actual divisor, and square root uses the square root of the reference operand. The last allowance is for rounding and output flush. The same operations give a sufficient rational check when the reference square roots are rational.
-/

namespace Lachesis.Adam

open Lachesis.Float Flow

set_option maxRecDepth 2048

structure Estimate (R : Type := ℝ) where
  value : R
  radius : R
  domain : Prop
  decision : Decidable domain

namespace Estimate

def Encloses (a : Estimate) (v : ℝ) : Prop := |v - a.value| ≤ a.radius

section

variable {R : Type} [Field R] [LinearOrder R]

def exact (v : R) : Estimate R := ⟨v,0,True,inferInstance⟩

def flush (a : Estimate R) : Estimate R :=
  ⟨a.value,a.radius + 1/2^126,a.domain,a.decision⟩

def add (a b : Estimate R) : Estimate R :=
  letI := a.decision
  letI := b.decision
  ⟨a.value+b.value,a.radius+b.radius,a.domain ∧ b.domain,inferInstance⟩

def sub (a b : Estimate R) : Estimate R :=
  letI := a.decision
  letI := b.decision
  ⟨a.value-b.value,a.radius+b.radius,a.domain ∧ b.domain,inferInstance⟩

def mul (a b : Estimate R) : Estimate R :=
  letI := a.decision
  letI := b.decision
  ⟨a.value*b.value,a.radius*(|b.value|+b.radius)+|a.value| *b.radius,a.domain ∧ b.domain,inferInstance⟩

def lower (a : Estimate R) : R := a.value-a.radius

def mag (a : Estimate R) : R := |a.value|+a.radius

def div (a b : Estimate R) : Estimate R :=
  letI := a.decision
  letI := b.decision
  ⟨a.value/b.value,(a.radius+|a.value/b.value| *b.radius)/b.lower,
    a.domain ∧ b.domain ∧ 1/2^126 ≤ b.lower ∧ b.mag ≤ 2^126,inferInstance⟩

def sqrt (a : Estimate R) (zero : Bool) (root : R → Option R) : Estimate R :=
  letI := a.decision
  let r := root a.value
  let v := r.getD 0
  ⟨v,a.radius/v,a.domain ∧ (1/2^126 ≤ a.lower ∨ a.value = 0 ∧ zero = true) ∧ r.isSome,inferInstance⟩

/-- Charge `k` units of relative error and a common absolute flush allowance. -/
def round (k maxExponent : Nat) (a : Estimate R) : Estimate R :=
  letI := a.decision
  ⟨a.value,a.radius + (k : R)/2^24*a.mag + 1/2^124,a.domain ∧ a.mag ≤ 2^maxExponent,inferInstance⟩

end

theorem Encloses.nonneg {a : Estimate} {z : ℝ} (h : a.Encloses z) : 0 ≤ a.radius :=
  (abs_nonneg _).trans h

theorem Encloses.mag {a : Estimate} {z : ℝ} (h : a.Encloses z) : |z| ≤ a.mag := by
  unfold Encloses at h
  unfold Estimate.mag
  linarith only [h,abs_sub_abs_le_abs_sub z a.value]

theorem Encloses.lower {a : Estimate} {z : ℝ} (h : a.Encloses z) : a.lower ≤ z := by
  unfold Encloses at h
  unfold Estimate.lower
  linarith only [(abs_le.mp h).1]

theorem Encloses.flush {a : Estimate} {w : Nat} (h : a.Encloses (real32 w))
    (hf : (f32.ex false w).fin = true) : a.flush.Encloses (ftz32 w) := by
  change |ftz32 w - a.value| ≤ a.radius + 1/2^126
  calc
    _ ≤ |ftz32 w - real32 w| + |real32 w - a.value| := abs_sub_le _ _ _
    _ ≤ 1/2^126 + a.radius := add_le_add (ftz_input_error hf).2 h
    _ = _ := add_comm ..

theorem Encloses.add {a b : Estimate} {x y : ℝ} (ha : a.Encloses x) (hb : b.Encloses y) :
    (a.add b).Encloses (x+y) := by
  change |x+y-(a.value+b.value)| ≤ a.radius+b.radius
  rw [show x+y-(a.value+b.value) = x-a.value+(y-b.value) by ring]
  exact (abs_add_le _ _).trans (add_le_add ha hb)

theorem Encloses.sub {a b : Estimate} {x y : ℝ} (ha : a.Encloses x) (hb : b.Encloses y) :
    (a.sub b).Encloses (x-y) := by
  change |x-y-(a.value-b.value)| ≤ a.radius+b.radius
  rw [show x-y-(a.value-b.value) = x-a.value-(y-b.value) by ring]
  exact (abs_sub _ _).trans (add_le_add ha hb)

theorem Encloses.mul {a b : Estimate} {x y : ℝ} (ha : a.Encloses x) (hb : b.Encloses y) :
    (a.mul b).Encloses (x*y) := by
  change |x*y-a.value*b.value| ≤ a.radius*(|b.value|+b.radius)+|a.value| *b.radius
  rw [show x*y-a.value*b.value = (x-a.value)*y+a.value*(y-b.value) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul ha hb.mag (abs_nonneg _) ha.nonneg)
    (mul_le_mul_of_nonneg_left hb (abs_nonneg _))

theorem Encloses.div {a b : Estimate} {x y : ℝ} (ha : a.Encloses x) (hb : b.Encloses y)
    (hc : 0 < b.lower) : (a.div b).Encloses (x/y) := by
  have hy := hc.trans_le hb.lower
  have hB : 0 < b.value := by
    unfold Estimate.lower at hc
    linarith only [hc,hb.nonneg]
  let Q := a.value/b.value
  have he : x/y-Q = ((x-a.value)-Q*(y-b.value))/y := by
    dsimp only [Q]
    field_simp
    ring
  change |x/y-Q| ≤ (a.radius+|Q| *b.radius)/b.lower
  rw [he,abs_div,abs_of_pos hy]
  refine (div_le_div_of_nonneg_right ((abs_sub _ _).trans ?_) hy.le).trans
    (div_le_div_of_nonneg_left (by have := ha.nonneg; have := hb.nonneg; positivity) hc hb.lower)
  rw [abs_mul]
  exact add_le_add ha (mul_le_mul_of_nonneg_left hb (abs_nonneg _))

theorem Encloses.sqrt {a : Estimate} {x : ℝ} {zero : Bool} (h : a.Encloses x) (hc : 0 < a.lower) :
    (a.sqrt zero (some ∘ Real.sqrt)).Encloses (Real.sqrt x) := by
  have hx := hc.trans_le h.lower
  have ha : 0 < a.value := by
    unfold Estimate.lower at hc
    linarith only [hc,h.nonneg]
  have hd : 0 < Real.sqrt a.value := Real.sqrt_pos.2 ha
  have hsum : 0 < Real.sqrt x+Real.sqrt a.value := by positivity
  change |Real.sqrt x-Real.sqrt a.value| ≤ a.radius/Real.sqrt a.value
  have eq : (Real.sqrt x-Real.sqrt a.value)*(Real.sqrt x+Real.sqrt a.value) = x-a.value := by
    nlinarith only [Real.sq_sqrt hx.le,Real.sq_sqrt ha.le]
  rw [← mul_div_cancel_right₀ (Real.sqrt x-Real.sqrt a.value) hsum.ne',eq,abs_div,abs_of_pos hsum]
  exact (div_le_div_of_nonneg_right h hsum.le).trans (div_le_div_of_nonneg_left h.nonneg hd (le_add_of_nonneg_left (Real.sqrt_nonneg _)))

theorem Encloses.round {a : Estimate} {x y : ℝ} {k maxExponent : Nat} (ha : a.Encloses x)
    (hr : |y-x| ≤ (k : ℝ)/2^24*|x| + 1/2^124) : (a.round k maxExponent).Encloses y := by
  have he := mul_le_mul_of_nonneg_left ha.mag (by positivity : 0 ≤ (k : ℝ)/2^24)
  exact (abs_sub_le _ x _).trans (by
    change |y-x| + |x-a.value| ≤ a.radius + (k : ℝ)/2^24*a.mag + 1/2^124
    calc
      _ ≤ ((k : ℝ)/2^24*a.mag + 1/2^124) + a.radius :=
        add_le_add (hr.trans (add_le_add_left he _)) ha
      _ = _ := by ring)

end Estimate

private def Expr.fixedZero (f : α → Nat) (a : Expr α) : Bool :=
  (a.fixedWord f).any fun w => (f32.ex true w).fin && !(f32.ex true w).finNZ

/-- A sufficient check for a zero after FTZ. Approximate division also gives zero on a zero numerator,
provided the divisor is inside its bounded range. -/
def Expr.zeroAfterFlush (f : α → Nat) : Expr α → Bool
  | .div x _ => x.fixedZero f
  | a => a.fixedZero f

private def Expr.estimateWith {R : Type} [Field R] [LinearOrder R]
    (word : Nat → R) (root : R → Option R) (f : α → Nat) : Expr α → Estimate R
  | .input a => .exact (word (f a))
  | .one => .exact 1
  | .add x y => ((x.estimateWith word root f).flush.add (y.estimateWith word root f).flush).round 1 120
  | .sub x y => ((x.estimateWith word root f).flush.sub (y.estimateWith word root f).flush).round 1 120
  | .mul x y => ((x.estimateWith word root f).flush.mul (y.estimateWith word root f).flush).round 1 120
  | .fma x y z =>
    (((x.estimateWith word root f).flush.mul (y.estimateWith word root f).flush).add (z.estimateWith word root f).flush).round 1 120
  | .div x y => ((x.estimateWith word root f).flush.div (y.estimateWith word root f).flush).round 6 40
  | .sqrt x => ((x.estimateWith word root f).flush.sqrt (x.zeroAfterFlush f) root).round 4 39

noncomputable def Expr.estimate (f : α → Nat) (a : Expr α) : Estimate :=
  a.estimateWith real32 (some ∘ Real.sqrt) f

theorem Expr.estimate_value (e : Expr α) (f : α → Nat) : (e.estimate f).value = e.real (real32 ∘ f) := by
  induction e <;> simp [estimate,estimateWith,real,Estimate.exact,Estimate.add,Estimate.sub,Estimate.mul,
    Estimate.div,Estimate.sqrt,Estimate.flush,Estimate.round] at * <;> simp [*]

private theorem pos_of_ftz {w : Nat} (hf : (f32.ex true w).fin = true) (h : 0 < ftz32 w) :
    (f32.ex true w).pos = true := by
  cases he : f32.ex true w with
  | num s n d q =>
    cases s <;> cases n <;> simp_all [ftz32,Ex.pos,num_value]
    rename_i n
    have hp : 0 ≤ ((↑n+1:ℝ)/d*2^q) := by positivity
    linarith
  | _ => simp [he,Ex.fin] at hf

variable {L : Type} {e : Env Nat L} {rs : List (StepOut L)} {x : Tape e rs} {base w : Nat}

private theorem approx_binary {fn : Fn} {p q : Origin}
    (h : Origin.Gives x base (.approx fn true [p,q]) w) :
    ∃ u v, Origin.Gives x base p u ∧ Origin.Gives x base q v ∧ Holds fn true [u,v] w :=
  match Origin.gives_approx.mp h with
  | ⟨_,.cons hu (.cons hv .nil),hr⟩ => ⟨_,_,hu,hv,hr⟩

private theorem approx_unary {fn : Fn} {p : Origin}
    (h : Origin.Gives x base (.approx fn true [p]) w) :
    ∃ u, Origin.Gives x base p u ∧ Holds fn true [u] w :=
  match Origin.gives_approx.mp h with
  | ⟨_,.cons hu .nil,hr⟩ => ⟨_,hu,hr⟩

private theorem Expr.fixedZero_sound (f : α → Nat) (a : Expr α) (src : α → Origin)
    (hown : ∀ i n, Origin.Gives x base (src i) n → n = f i)
    (h : Origin.Gives x base (a.origin src) w) (hz : a.fixedZero f = true) : ftz32 w = 0 := by
  cases hf : a.fixedWord f with
  | none => simp [Expr.fixedZero,hf] at hz
  | some u =>
    rw [a.fixedWord_eq f src hown h _ hf]
    simp only [Expr.fixedZero,hf,Option.any, Bool.and_eq_true,Bool.not_eq_true'] at hz
    rcases he : f32.ex true u with _ | _ | ⟨s,n,d,q⟩
    · simp [he,Ex.fin] at hz
    · simp [he,Ex.fin] at hz
    · cases n
      · simp [ftz32,he,Ex.toRat]
      · simp [he,Ex.finNZ] at hz

theorem Expr.error (f : α → Nat) (a : Expr α) (src : α → Origin)
    (hown : ∀ i n, Origin.Gives x base (src i) n → n = f i)
    (hfin : ∀ i, (f32.ex false (f i)).fin = true)
    (hd : (a.estimate f).domain) (h : Origin.Gives x base (a.origin src) w) :
    (f32.ex false w).fin = true ∧ (a.estimate f).Encloses (real32 w) ∧
      (a.zeroAfterFlush f = true → ftz32 w = 0) := by
  induction a generalizing w with
  | input i =>
    have hz := (.input i : Expr α).fixedZero_sound f src hown h
    obtain rfl := hown i w h
    exact ⟨hfin i, by simp [estimate,estimateWith,Estimate.Encloses,Estimate.exact], hz⟩
  | one =>
    obtain ⟨n,hn,hw⟩ := h.unary
    have he := Origin.Gives.imm hn
    refine ⟨?_,?_,(.one : Expr α).fixedZero_sound f src hown h⟩ <;>
      rw [Origin.determined rfl hw,he]
    · rfl
    · simp [estimate,estimateWith,Estimate.Encloses,Estimate.exact,real32,Float.f32_one,AluOp.apply]
  | add a b ia ib =>
    obtain ⟨u,v,hu,hv,hr⟩ := h.binary
    obtain ⟨fu,eu,_⟩ := ia hd.1.1 hu
    obtain ⟨fv,ev,_⟩ := ib hd.1.2 hv
    have hest := (eu.flush fu).add (ev.flush fv)
    obtain ⟨fw,he⟩ := add_ftz hr fu fv (hest.mag.trans hd.2)
    exact ⟨fw,hest.round (by simpa only [Nat.cast_one,one_div,div_eq_mul_inv,one_mul,mul_comm] using he),
      (Expr.add a b).fixedZero_sound f src hown h⟩
  | sub a b ia ib =>
    obtain ⟨u,v,hu,hv,hr⟩ := h.binary
    obtain ⟨fu,eu,_⟩ := ia hd.1.1 hu
    obtain ⟨fv,ev,_⟩ := ib hd.1.2 hv
    have hest := (eu.flush fu).sub (ev.flush fv)
    obtain ⟨fw,he⟩ := sub_ftz hr fu fv (hest.mag.trans hd.2)
    exact ⟨fw,hest.round (by simpa only [Nat.cast_one,one_div,div_eq_mul_inv,one_mul,mul_comm] using he),
      (Expr.sub a b).fixedZero_sound f src hown h⟩
  | mul a b ia ib =>
    obtain ⟨u,v,hu,hv,hr⟩ := h.binary
    obtain ⟨fu,eu,_⟩ := ia hd.1.1 hu
    obtain ⟨fv,ev,_⟩ := ib hd.1.2 hv
    have hest := (eu.flush fu).mul (ev.flush fv)
    obtain ⟨fw,he⟩ := mul_ftz hr fu fv (hest.mag.trans hd.2)
    exact ⟨fw,hest.round (by simpa only [Nat.cast_one,one_div,div_eq_mul_inv,one_mul,mul_comm] using he),
      (Expr.mul a b).fixedZero_sound f src hown h⟩
  | fma a b c ia ib ic =>
    obtain ⟨u,v,z,hu,hv,hz,hr⟩ := h.ternary
    obtain ⟨fu,eu,_⟩ := ia hd.1.1.1 hu
    obtain ⟨fv,ev,_⟩ := ib hd.1.1.2 hv
    obtain ⟨fz,ez,_⟩ := ic hd.1.2 hz
    have hest := ((eu.flush fu).mul (ev.flush fv)).add (ez.flush fz)
    obtain ⟨fw,he⟩ := fma_ftz hr fu fv fz (hest.mag.trans hd.2)
    exact ⟨fw,hest.round (by simpa only [Nat.cast_one,one_div,div_eq_mul_inv,one_mul,mul_comm] using he),
      (Expr.fma a b c).fixedZero_sound f src hown h⟩
  | div a b ia ib =>
    obtain ⟨u,v,hu,hv,hr⟩ := approx_binary h
    obtain ⟨fu,eu,_⟩ := ia hd.1.1 hu
    obtain ⟨fv,ev,_⟩ := ib hd.1.2.1 hv
    have hl := hd.1.2.2.1.trans (ev.flush fv).lower
    have hp : 0 < ftz32 v := (by positivity : (0:ℝ) < 1/2^126).trans_le hl
    have hpos := pos_of_ftz (ftz_input_error fv).1 hp
    have hn : (f32.ex true v).finNZ = true := by
      cases he : f32.ex true v <;> simp [he,Ex.pos,Ex.finNZ] at hpos ⊢
      rename_i s n d q
      cases s <;> cases n <;> simp_all [Ex.pos,Ex.finNZ]
    have h := (eu.flush fu).div (ev.flush fv) ((by positivity : (0:ℝ) < 1/2^126).trans_le hd.1.2.2.1)
    have hupper := (ev.flush fv).mag.trans hd.1.2.2.2
    have hrat : (2:ℚ)^(-126:ℤ) ≤ |(f32.ex true v).toRat| := by
      have : (2:ℝ)^(-126:ℤ) ≤ |ftz32 v| := by
        rw [abs_of_pos hp]
        convert hl using 1 <;> norm_num
      unfold ftz32 at this
      apply (Rat.cast_le (K := ℝ)).mp
      simpa only [Rat.cast_zpow,Rat.cast_ofNat,Rat.cast_abs] using this
    have hrat' : |(f32.ex true v).toRat| ≤ (2:ℚ)^(126:ℤ) := by
      have : |ftz32 v| ≤ (2:ℝ)^(126:ℤ) := by simpa using hupper
      unfold ftz32 at this
      exact_mod_cast this
    obtain ⟨fw,he,-⟩ := div_error hr (ftz_input_error fu).1 hn hrat hrat' (h.mag.trans hd.2)
    exact ⟨fw,h.round (by norm_num; linarith only [he]),
      fun hz => div_zero hr (ftz_input_error fu).1 hn hrat hrat' (a.fixedZero_sound f src hown hu hz)⟩
  | sqrt a ia =>
    obtain ⟨u,hu,hr⟩ := approx_unary h
    obtain ⟨fu,eu,hzero⟩ := ia hd.1.1 hu
    suffices hb : (f32.ex false w).fin = true ∧ ((Expr.sqrt a).estimate f).Encloses (real32 w) from
      ⟨hb.1,hb.2,(Expr.sqrt a).fixedZero_sound f src hown h⟩
    rcases hd.1.2.1 with hpos | ⟨href,hz⟩
    · have hl := hpos.trans (eu.flush fu).lower
      have hp : 0 < ftz32 u := (by positivity : (0:ℝ) < 1/2^126).trans_le hl
      have hh := (eu.flush fu).sqrt (zero := a.zeroAfterFlush f)
        ((by positivity : (0:ℝ) < 1/2^126).trans_le hpos)
      have hs : 0 ≤ Real.sqrt (ftz32 u) := Real.sqrt_nonneg _
      have hu' := hh.mag.trans hd.2
      rw [abs_of_nonneg hs] at hu'
      obtain ⟨fw,he⟩ := sqrt_error hr (pos_of_ftz (ftz_input_error fu).1 hp) hu'
      exact ⟨fw,hh.round (by rw [abs_of_nonneg hs]; norm_num; linarith only [he])⟩
    · change (a.estimateWith real32 (some ∘ Real.sqrt) f).value = 0 at href
      obtain ⟨fw,he⟩ := sqrt_zero hr fu (hzero hz)
      exact ⟨fw,by simp [estimate,estimateWith,Estimate.Encloses,Estimate.round,Estimate.mag,
        Estimate.sqrt,Estimate.flush,href,he]⟩

private def rationalRoot (r : ℚ) : Option ℚ :=
  let s := Rat.sqrt r
  if s * s = r then some s else none

private theorem rationalRoot_sound {q r : ℚ} (hr : rationalRoot q = some r) :
    (r : ℝ) = Real.sqrt (q : ℝ) := by
  dsimp only [rationalRoot] at hr
  split at hr
  · next hsq =>
    obtain rfl := (Option.some.inj hr).symm
    have hsq' : (Rat.sqrt q : ℝ) * (Rat.sqrt q : ℝ) = q := by exact_mod_cast hsq
    rw [← hsq', Real.sqrt_mul_self (by exact_mod_cast Rat.sqrt_nonneg q)]
  · contradiction

private def Estimate.Casts (q : Estimate ℚ) (r : Estimate ℝ) : Prop :=
  q.domain → (q.value : ℝ) = r.value ∧ (q.radius : ℝ) = r.radius ∧ r.domain

namespace Estimate.Casts

variable {qa qb : Estimate ℚ} {ra rb : Estimate ℝ}

private theorem flush (h : qa.Casts ra) : qa.flush.Casts ra.flush := by
  intro hd
  obtain ⟨hv,hr,hdom⟩ := h hd
  refine ⟨hv,?_,hdom⟩
  simp [Estimate.flush,Rat.cast_add,Rat.cast_pow,hr]

private theorem add (ha : qa.Casts ra) (hb : qb.Casts rb) : (qa.add qb).Casts (ra.add rb) := by
  intro hd
  obtain ⟨ha₁,ha₂,ha₃⟩ := ha hd.1
  obtain ⟨hb₁,hb₂,hb₃⟩ := hb hd.2
  exact ⟨by simp [Estimate.add,Rat.cast_add,ha₁,hb₁],by simp [Estimate.add,Rat.cast_add,ha₂,hb₂],ha₃,hb₃⟩

private theorem sub (ha : qa.Casts ra) (hb : qb.Casts rb) : (qa.sub qb).Casts (ra.sub rb) := by
  intro hd
  obtain ⟨ha₁,ha₂,ha₃⟩ := ha hd.1
  obtain ⟨hb₁,hb₂,hb₃⟩ := hb hd.2
  exact ⟨by simp [Estimate.sub,Rat.cast_sub,ha₁,hb₁],by simp [Estimate.sub,Rat.cast_add,ha₂,hb₂],ha₃,hb₃⟩

private theorem mul (ha : qa.Casts ra) (hb : qb.Casts rb) : (qa.mul qb).Casts (ra.mul rb) := by
  intro hd
  obtain ⟨ha₁,ha₂,ha₃⟩ := ha hd.1
  obtain ⟨hb₁,hb₂,hb₃⟩ := hb hd.2
  refine ⟨by simp [Estimate.mul,Rat.cast_mul,ha₁,hb₁],?_,ha₃,hb₃⟩
  simp [Estimate.mul,Rat.cast_add,Rat.cast_mul,Rat.cast_abs,ha₁,ha₂,hb₁,hb₂]

private theorem div (ha : qa.Casts ra) (hb : qb.Casts rb) : (qa.div qb).Casts (ra.div rb) := by
  intro hd
  obtain ⟨ha₁,ha₂,ha₃⟩ := ha hd.1
  obtain ⟨hb₁,hb₂,hb₃⟩ := hb hd.2.1
  have hlo : ((1/2^126 : ℚ) : ℝ) ≤ (qb.lower : ℝ) := (Rat.cast_le (K := ℝ)).mpr hd.2.2.1
  have hmag : (qb.mag : ℝ) ≤ 2^126 := by exact_mod_cast hd.2.2.2
  refine ⟨by simp [Estimate.div,Rat.cast_div,ha₁,hb₁],?_,ha₃,hb₃,?_,?_⟩
  · simp [Estimate.div,Estimate.lower,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_abs,ha₁,ha₂,hb₁,hb₂]
  · simpa [Estimate.lower,Rat.cast_div,Rat.cast_pow,Rat.cast_sub,hb₁,hb₂] using hlo
  · simpa [Estimate.mag,Rat.cast_abs,Rat.cast_add,hb₁,hb₂] using hmag

private theorem sqrt {zero : Bool} (h : qa.Casts ra) :
    (qa.sqrt zero rationalRoot).Casts (ra.sqrt zero (some ∘ Real.sqrt)) := by
  intro hd
  obtain ⟨hv,hr,hdom⟩ := h hd.1
  obtain ⟨q,hq⟩ := Option.isSome_iff_exists.mp hd.2.2
  have hs : (q : ℝ) = Real.sqrt ra.value := by rw [← hv, rationalRoot_sound hq]
  refine ⟨by simpa [Estimate.sqrt,hq] using hs,?_,hdom,?_,rfl⟩
  · simp [Estimate.sqrt,hq,Rat.cast_div,hr,hs]
  · rcases hd.2.1 with hlo | ⟨hz,hcheck⟩
    · left
      have hc : ((1/2^126 : ℚ) : ℝ) ≤ (qa.lower : ℝ) := (Rat.cast_le (K := ℝ)).mpr hlo
      simpa [Estimate.lower,Rat.cast_div,Rat.cast_pow,Rat.cast_sub,hv,hr] using hc
    · exact Or.inr ⟨by rw [← hv,hz,Rat.cast_zero],hcheck⟩

private theorem round {k maxExponent : Nat} (h : qa.Casts ra) :
    (qa.round k maxExponent).Casts (ra.round k maxExponent) := by
  intro hd
  obtain ⟨hv,hr,hdom⟩ := h hd.1
  have hcap : (qa.mag : ℝ) ≤ 2^maxExponent := by exact_mod_cast hd.2
  refine ⟨hv,?_,hdom,?_⟩
  · simp [Estimate.round,Estimate.mag,Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_abs,Rat.cast_pow,hv,hr]
  · simpa [Estimate.mag,Rat.cast_add,Rat.cast_abs,hv,hr] using hcap

end Estimate.Casts

/-- A computable instance of the estimate whose domain requires rational reference square roots. -/
def Expr.rationalEstimate (f : α → Nat) (a : Expr α) : Estimate ℚ :=
  a.estimateWith (fun w => (f32.ex false w).toRat) rationalRoot f

set_option maxHeartbeats 800000 in
theorem Expr.rationalEstimate_sound (f : α → Nat) (a : Expr α) (h : (a.rationalEstimate f).domain) :
    ((a.rationalEstimate f).value : ℝ) = (a.estimate f).value ∧
    ((a.rationalEstimate f).radius : ℝ) = (a.estimate f).radius ∧ (a.estimate f).domain := by
  suffices hc : (a.rationalEstimate f).Casts (a.estimate f) from hc h
  clear h
  induction a with
  | input i => exact fun _ => ⟨rfl, by simp [Expr.rationalEstimate,Expr.estimate,Expr.estimateWith,Estimate.exact],trivial⟩
  | one => exact fun _ => by simp [Expr.rationalEstimate,Expr.estimate,Expr.estimateWith,Estimate.exact]
  | add a b ha hb => simpa only [Expr.rationalEstimate,Expr.estimate,Expr.estimateWith] using (ha.flush.add hb.flush).round (k := 1) (maxExponent := 120)
  | sub a b ha hb => simpa only [Expr.rationalEstimate,Expr.estimate,Expr.estimateWith] using (ha.flush.sub hb.flush).round (k := 1) (maxExponent := 120)
  | mul a b ha hb => simpa only [Expr.rationalEstimate,Expr.estimate,Expr.estimateWith] using (ha.flush.mul hb.flush).round (k := 1) (maxExponent := 120)
  | fma a b c ha hb hc =>
    simpa only [Expr.rationalEstimate,Expr.estimate,Expr.estimateWith]
      using ((ha.flush.mul hb.flush).add hc.flush).round (k := 1) (maxExponent := 120)
  | div a b ha hb => simpa only [Expr.rationalEstimate,Expr.estimate,Expr.estimateWith] using (ha.flush.div hb.flush).round (k := 6) (maxExponent := 40)
  | sqrt a ha =>
    simpa only [Expr.rationalEstimate,Expr.estimate,Expr.estimateWith]
      using (ha.flush.sqrt (zero := a.zeroAfterFlush f)).round (k := 4) (maxExponent := 39)

#print axioms Expr.rationalEstimate_sound

end Lachesis.Adam
