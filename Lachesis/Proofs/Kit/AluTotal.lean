import Proofs.Kit.Step

/-! # Existence of scalar and packed arithmetic results -/

namespace Lachesis.AluOp

open Lachesis.Float (Fmt f16 f32)

/-- Test only what packing the rounded results needs. The canonical NaN
and the largest finite number and infinity of each sign, placed above the
format's low bits (`Fmt.round`), must fit a lane. -/
def bounded (f : Fmt) :=
  f.canon * 2 ^ f.low < 2 ^ f.bits && (f.model (f.canon * 2 ^ f.low)).isNaN &&
    [false,true].all fun neg =>
      (f.sign neg + f.maxFin) * 2 ^ f.low < 2 ^ f.bits && (f.inf neg).all fun n => n * 2 ^ f.low < 2 ^ f.bits

private theorem works {f : Fmt} (h : bounded f) :
    f.canon * 2 ^ f.low < 2 ^ f.bits ∧ (f.model (f.canon * 2 ^ f.low)).isNaN = true := by
  simpa only [Bool.and_eq_true,decide_eq_true_eq] using (Bool.and_eq_true_iff.mp h).1

private theorem round_fits {f : Fmt} (hf : bounded f)
    {m : Float.Mode} {ftz sf : Bool} {x : Float.Ex} {r : Nat}
    (h : f.round m ftz sf x = some r) : r < 2 ^ f.bits := by
  have sign (neg : Bool) : (f.sign neg + f.maxFin) * 2 ^ f.low < 2 ^ f.bits ∧
      ∀ n, f.inf neg = some n → n * 2 ^ f.low < 2 ^ f.bits := by
    have both := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hf).2 neg (by cases neg <;> simp)
    obtain ⟨small,inf⟩ := Bool.and_eq_true_iff.mp both
    exact ⟨of_decide_eq_true small,fun n hit => by simpa [hit] using inf⟩
  unfold Fmt.round at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨a, h, rfl⟩ := h
  cases x with
  | nan c =>
    cases c <;> simp at h
    · obtain ⟨-, rfl⟩ := h
      simpa [Fmt.sign] using (sign false).1
    exact h ▸ (works hf).1
  | inf neg =>
    simp only at h
    split at h
    · cases h; exact (sign neg).1
    exact (sign neg).2 _ h
  | num neg n d q =>
    have small := (sign neg).1
    simp only at h
    split_ifs at h
    all_goals first | exact (sign neg).2 _ h | (cases h; exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) small)

/-- Restrict the result formats and exclude 16-bit negation, which has
no result on −32768 (D-NEG), and `fns`, which has none from a base past 31. -/
def supports (test : Fmt → Bool) : AluOp → Bool
  | .flt _ f .. | .fcvt _ f .. | .rs f .. => test f
  | .neg w => w != 16
  | .fns => false
  | _ => true

/-- The operations given a value on every input: the arbitrary-format arithmetic and conversion constructors at fp32
and fp16, and every other but `neg` at 16 bits, which has none at −32768 (D-NEG), and `fns`. -/
def standard := supports (fun f => decide (f = f32 ∨ f = f16))

private theorem round_lt {f : Fmt} (hf : f = f32 ∨ f = f16)
    {m : Float.Mode} {ftz sf : Bool} {x : Float.Ex} {r : Nat}
    (h : f.round m ftz sf x = some r) : r < 2 ^ f.bits := by
  exact round_fits (by rcases hf with rfl | rfl <;> decide) h

/-- Pack low lanes first, filling absent lanes with the given word. -/
private theorem pack_lanes (w fill : Nat) (es : List (Option Nat))
    (hb : ∀ e ∈ es, e.getD fill < 2 ^ w) :
    ∃ n, n < 2 ^ (w * es.length) ∧ ∀ e i, (e, i) ∈ es.zipIdx →
      bits n (i * w) w = e.getD fill := by
  induction es with
  | nil => exact ⟨0, by simp, fun _ _ h => by simp at h⟩
  | cons e es ih =>
    obtain ⟨p, hp, he⟩ := ih (fun v hv => hb v (List.mem_cons_of_mem _ hv))
    have hl := hb e List.mem_cons_self
    refine ⟨e.getD fill + 2 ^ w * p, ?_, ?_⟩
    · calc
        _ < 2 ^ w + 2 ^ w * p := Nat.add_lt_add_right hl _
        _ = 2 ^ w * (p + 1) := by rw [Nat.mul_succ, Nat.add_comm]
        _ ≤ 2 ^ w * 2 ^ (w * es.length) := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hp)
        _ = _ := by rw [List.length_cons, Nat.mul_succ, pow_add, Nat.mul_comm]
    · intro v i hv
      rw [List.zipIdx_cons, List.zipIdx_succ, List.mem_cons] at hv
      rcases hv with hv | hv
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hv
        simp [bits, Nat.mod_eq_of_lt hl]
      · obtain ⟨⟨u, j⟩, hj, h⟩ := List.mem_map.mp hv
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        have hdiv : (e.getD fill + 2 ^ w * p) / 2 ^ w = p := by
          rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos w), Nat.div_eq_of_lt hl, Nat.zero_add]
        rw [bits, Nat.succ_mul, Nat.add_comm (j * w), pow_add, ← Nat.div_div_eq_div_mul, hdiv]
        exact he _ _ hj

private theorem total {test : Fmt → Bool} (o : AluOp) (hf : o.supports test)
    (canon_valid : ∀ {f}, test f → f.canon * 2 ^ f.low < 2 ^ f.bits ∧ (f.model (f.canon * 2 ^ f.low)).isNaN = true)
    (rounded : ∀ {f}, test f → ∀ {m : Float.Mode} {ftz sf : Bool} {x : Float.Ex} {r : Nat},
      f.round m ftz sf x = some r → r < 2 ^ f.bits)
    (xs : List Nat) : ∃ n, o.gives xs n := by
  cases hu : o.unspec xs with
  | none => exact ⟨o.apply xs, by simp only [gives, hu, beq_self_eq_true]⟩
  | some ok =>
    simp only [gives, hu]
    cases o <;> simp only [unspec, lanes, reduceCtorEq] at hu
    case neg w =>
      simp only [supports, bne_iff_ne, ne_eq] at hf
      split at hu <;> simp_all
    case fns => simp [supports] at hf
    case any => obtain rfl := Option.some.inj hu; exact ⟨0, decide_eq_true (Nat.two_pow_pos _)⟩
    case div | rem | bfe | bfi =>
      split at hu <;> first | contradiction |
        simp only [ite_eq_iff, Option.some.injEq, reduceCtorEq, and_false, or_false] at hu
      all_goals
        obtain ⟨-, rfl⟩ := hu
        exact ⟨0, decide_eq_true (Nat.two_pow_pos _)⟩
    all_goals
      simp only [supports] at hf
      simp only [ite_eq_iff, Option.some.injEq, reduceCtorEq, and_false, false_or] at hu
      obtain ⟨-, rfl⟩ := hu
      obtain ⟨hc, hnan⟩ := canon_valid hf
      simp only [Bool.and_eq_true_iff, decide_eq_true_eq, List.all_eq_true]
      exact Exists.imp (by
        intro n hn
        refine ⟨hn.1, ?_⟩
        rintro ⟨e, i⟩ hm
        dsimp only
        rw [hn.2 e i hm]
        cases e with
        | none => exact hnan
        | some v => exact beq_self_eq_true v) (pack_lanes _ _ _ (by
          intro e hm
          cases e with
          | none => exact hc
          | some v =>
            try obtain ⟨x, -, hm⟩ := List.mem_flatMap.mp hm
            obtain ⟨i, -, hi⟩ := List.mem_map.mp hm
            exact rounded hf hi))

theorem gives_total (o : AluOp) (hf : o.standard) (xs : List Nat) : ∃ n, o.gives xs n := by
  refine total (test := fun f => decide (f = f32 ∨ f = f16)) o hf ?_ ?_ xs
  · intro f h
    rcases of_decide_eq_true h with rfl | rfl <;> decide
  · intro f h _ _ _ _ _ hit
    exact round_lt (of_decide_eq_true h) hit

/-- The same construction works for any result format passing the packing checks. -/
theorem exists_result (o : AluOp) (hf : o.supports bounded) (xs : List Nat) : ∃ n, o.gives xs n :=
  total o hf works (fun {_} h {_ _ _ _ _} hit => round_fits h hit) xs

end Lachesis.AluOp
