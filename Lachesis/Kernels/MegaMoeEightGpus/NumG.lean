import Kernels.MegaMoeEightGpus.Code
import Kernels.MegaMoeEightGpus.NumF

/-! # The epilogues' arithmetic: two numbers in one register -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Lachesis.MegaMoeEightGpus.Num
open Lachesis.Float FloatLib.Floats.Formats.BinaryInterchange

/-! ## An instruction on two numbers is one on each -/

theorem fits {f : Fmt} (hf : AluOp.bounded f = true) {m : Mode} {ftz sf : Bool} {x : Ex} {r : ℕ} (h : f.round m ftz sf x = some r) : r < 2 ^ f.bits := by
  unfold AluOp.bounded at hf
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_cons, List.all_nil, Bool.and_true] at hf
  obtain ⟨⟨h1, -⟩, ⟨h2, h3⟩, h4, h5⟩ := hf
  have sg : ∀ neg, (f.sign neg + f.maxFin) * 2 ^ f.low < 2 ^ f.bits := by rintro (_ | _) <;> assumption
  have hi : ∀ neg n, f.inf neg = some n → n * 2 ^ f.low < 2 ^ f.bits := by
    rintro (_ | _) n hn
    · simpa [hn] using h3
    · simpa [hn] using h5
  unfold Fmt.round at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨a, h, rfl⟩ := h
  cases x with
  | nan c =>
    cases c
    · simp only [Bool.false_eq_true, ite_false] at h
      split at h
      · cases h; have := sg false; simpa [Fmt.sign] using this
      · cases h
    · simp only [ite_true] at h; cases h; exact h1
  | inf neg =>
    simp only at h
    split at h
    · cases h; exact sg neg
    · exact hi neg _ h
  | num neg n d q =>
    simp only at h
    split_ifs at h
    all_goals first | exact hi neg _ h | (cases h; exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) (sg neg))

theorem bits_two {w a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w) : bits (a + 2 ^ w * (b + 2 ^ w * 0)) 0 w = a ∧ bits (a + 2 ^ w * (b + 2 ^ w * 0)) w w = b := by
  unfold bits
  rw [Nat.mul_zero, Nat.add_zero, Nat.pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.add_mul_div_left _ _ (Nat.two_pow_pos w), Nat.div_eq_of_lt ha, Nat.zero_add, Nat.mod_eq_of_lt hb]
  exact ⟨rfl, rfl⟩

/-- The first of two, or the second. -/
def sel (i a b : ℕ) : ℕ := if i = 0 then a else b
theorem two {i : ℕ} (hi : i < 2) : i = 0 ∨ i = 1 := by omega

/-- Bits `z` are the rounded value `r`, any NaN where that is none. -/
def Rounds (f : Fmt) (r : Option ℕ) (z : ℕ) : Prop := match r with | some v => z = v | none => (f.model z).isNaN = true
/-- What the model asks of a computation with one number or two, `r` and `r'` their rounded values. -/
theorem of_one {f : Fmt} {o : Arith ⊕ CvtSrc × Bool} {op : AluOp} (ho : op = match o with | .inl a => .flt a f 1 .rn false false | .inr (s, sf) => .fcvt s f 1 1 .rn false false sf) {xs : List ℕ} {r : Option ℕ} (hl : op.lanes xs = some (f, [r])) {z : ℕ} (hz : z < 2 ^ f.bits)
    (h : Rounds f r z) : op.gives xs z = true := by
  have hu : op.unspec xs = if ([r] : List (Option ℕ)).all (·.isSome) then none else some fun n => decide (n < 2 ^ (f.bits * 1)) && ([r] : List (Option ℕ)).zipIdx.all fun (e, i) => let b := bits n (i * f.bits) f.bits; match e with | some v => b == v | none => (f.model b).isNaN := by
    subst ho; rcases o with a | ⟨s, sf⟩ <;> (simp only [AluOp.unspec]; rw [hl]; rfl)
  have ha : op.apply xs = [r].foldr (fun e acc => e.getD (f.canon * 2 ^ f.low) + 2 ^ f.bits * acc) 0 := by
    subst ho; rcases o with a | ⟨s, sf⟩ <;> (simp only [AluOp.apply]; rw [hl])
  unfold AluOp.gives
  rw [hu, ha]
  cases r with
  | some v => simpa [Rounds] using h
  | none =>
    simp only [List.all_cons, List.all_nil, Option.isSome_none, Bool.false_and, Bool.false_eq_true, ite_false, Nat.mul_one, List.zipIdx_cons, List.zipIdx_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, Nat.zero_mul]
    exact ⟨hz, by rw [show bits z 0 f.bits = z by simp [bits, Nat.mod_eq_of_lt hz]]; exact h⟩
theorem of_two {f : Fmt} {o : Arith ⊕ CvtSrc × Bool} {op : AluOp} (ho : op = match o with | .inl a => .flt a f 2 .rn false false | .inr (s, sf) => .fcvt s f 2 1 .rn false false sf) {xs : List ℕ} {r r' : Option ℕ} (hl : op.lanes xs = some (f, [r, r']))
    (h1 : ∀ v, r = some v → v < 2 ^ f.bits) (h2 : ∀ v, r' = some v → v < 2 ^ f.bits) {w : ℕ} (h : op.gives xs w = true) :
    ∀ i < 2, Rounds f (if i = 0 then r else r') (bits w (f.bits * i) f.bits) := by
  have hu : op.unspec xs = if [r, r'].all (·.isSome) then none else some fun n => decide (n < 2 ^ (f.bits * 2)) && [r, r'].zipIdx.all fun (e, i) => let b := bits n (i * f.bits) f.bits; match e with | some v => b == v | none => (f.model b).isNaN := by
    subst ho; rcases o with a | ⟨s, sf⟩ <;> (simp only [AluOp.unspec]; rw [hl]; rfl)
  have ha : op.apply xs = [r, r'].foldr (fun e acc => e.getD (f.canon * 2 ^ f.low) + 2 ^ f.bits * acc) 0 := by
    subst ho; rcases o with a | ⟨s, sf⟩ <;> (simp only [AluOp.apply]; rw [hl])
  unfold AluOp.gives at h
  rw [hu, ha] at h
  by_cases hs : [r, r'].all (·.isSome) = true
  · rw [ite_eq_left hs] at h
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hs
    obtain ⟨u, rfl⟩ := Option.isSome_iff_exists.1 hs.1
    obtain ⟨v, rfl⟩ := Option.isSome_iff_exists.1 hs.2
    simp only [List.foldr_cons, List.foldr_nil, Option.getD_some, beq_iff_eq] at h
    obtain ⟨e1, e2⟩ := bits_two (h1 _ rfl) (h2 _ rfl)
    intro i hi
    rcases two hi with rfl | rfl
    · simpa [h, Rounds] using e1
    · simpa [h, Rounds] using e2
  · rw [ite_eq_right hs] at h
    simp only [List.zipIdx_cons, List.zipIdx_nil, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Nat.zero_mul, Nat.zero_add, Nat.one_mul] at h
    intro i hi
    rcases two hi with rfl | rfl
    · have := h.2.1; cases r <;> simpa [Rounds] using this
    · have := h.2.2; cases r' <;> simpa [Rounds] using this

/-- **A conversion of two numbers is one of each**, the last source below. -/
theorem convert_two {f : Fmt} (hf : AluOp.bounded f = true) {s : CvtSrc} {sf : Bool} {x y w : ℕ} (h : (AluOp.fcvt s f 2 1 .rn false false sf).gives [y, x] w) {i : ℕ} (hi : i < 2) :
    (AluOp.fcvt s f 1 1 .rn false false sf).gives [sel i x y] (bits w (f.bits * i) f.bits) := by
  let r := fun x => f.round .rn (cvtFtz false f) sf (s.ex false x)
  have l1 : ∀ x, (AluOp.fcvt s f 1 1 .rn false false sf).lanes [x] = some (f, [r x]) := fun x => by simp [AluOp.lanes, r]
  have l2 : (AluOp.fcvt s f 2 1 .rn false false sf).lanes [y, x] = some (f, [r x, r y]) := by simp [AluOp.lanes, r]
  have := of_two (o := .inr (s, sf)) rfl l2 (fun _ h => fits hf h) (fun _ h => fits hf h) h i hi
  refine of_one (o := .inr (s, sf)) rfl (l1 _) (Nat.mod_lt _ (Nat.two_pow_pos _)) ?_
  rcases two hi with rfl | rfl <;> exact this

theorem bf16_ex_mod (w : ℕ) : bf16.ex false (w % 2 ^ 16) = bf16.ex false w := by
  have h : bf16.model (w % 2 ^ 16) = bf16.model w := by
    simp only [Fmt.model, show bf16.low = 0 from rfl, pow_zero, Nat.div_one]
    exact Model.ofNatBits_toNatBits (Model.ofNatBits (fmt := bf16.toFloatFormat) w)
  simp only [Fmt.ex, Fmt.decode, h]
/-- **An operation on two bf16 numbers is one on each.** -/
theorem half_two {a : Arith} {xs : List ℕ} {w : ℕ} (h : (flb a 2).gives xs w) {i : ℕ} (hi : i < 2) : (flb a 1).gives (xs.map (bits · (16 * i) 16)) (bits w (16 * i) 16) := by
  let r := fun i => bf16.round .rn false false (a.eval .rn (xs.map fun x => bf16.ex false (x / 2 ^ (i * 16))))
  have l1 : (flb a 1).lanes (xs.map (bits · (16 * i) 16)) = some (bf16, [r i]) := by
    unfold flb
    rw [AluOp.lanes_flt_one]
    simp only [List.map_map, r, Bool.false_eq_true, ite_false]
    congr 5
    refine List.map_congr_left fun x _ => ?_
    rw [Function.comp_apply, bits, bf16_ex_mod, Nat.mul_comm]
  have l2 : (flb a 2).lanes xs = some (bf16, [r 0, r 1]) := rfl
  have := of_two (o := .inl a) rfl l2 (fun _ h => fits (by decide) h) (fun _ h => fits (by decide) h) h i hi
  refine of_one (o := .inl a) rfl l1 (Nat.mod_lt _ (by decide)) ?_
  rcases two hi with rfl | rfl <;> exact this
end Lachesis.MegaMoeEightGpus.Num
