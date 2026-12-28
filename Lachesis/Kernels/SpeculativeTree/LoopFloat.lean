import Kernels.SpeculativeTree.Spec
import Proofs.Kit.Step
import Proofs.Kit.Value.Round.Word

/-! Walk PCs 69–76. A floating result can have arbitrary NaN bits. Its
decoded value agrees with the representative used by the specification.
The child word itself is retained, including its original payload. -/

namespace Lachesis.SpeculativeTree.Loop
open Lachesis.Float

set_option maxRecDepth 4096

private theorem ex_nan {x : Nat} (h : (f32.model x).isNaN) :
    f32.ex false x = .nan false := by
  simp [Fmt.ex, Fmt.decode, h]

/-- The fact needed of an actual floating computation when the next
operations on the result are arithmetic or comparisons. -/
theorem ex_fp {op : Arith} {a a' b b' w : Nat}
    (h : (AluOp.flt op f32 1 .rn false false).gives [a,b] w)
    (ha : f32.ex false a = f32.ex false a')
    (hb : f32.ex false b = f32.ex false b') :
    f32.ex false w = f32.ex false (fp op a' b') := by
  have h' := AluOp.gives_f32_apply op .rn false false [a',b']
  cases e : f32.round .rn false false (op.eval .rn ([a',b'].map (f32.ex false))) with
  | some r =>
    have e' : f32.round .rn false false (op.eval .rn ([a,b].map (f32.ex false))) = some r :=
      by simpa only [List.map_cons, List.map_nil, ha, hb] using e
    have hw := (AluOp.gives_flt_some (o := op) (sat := false) (xs := [a,b]) e').mp h
    have hw' := (AluOp.gives_flt_some (o := op) (sat := false) (xs := [a',b']) e).mp h'
    exact congrArg _ (hw.trans hw'.symm)
  | none =>
    have e' : f32.round .rn false false (op.eval .rn ([a,b].map (f32.ex false))) = none :=
      by simpa only [List.map_cons, List.map_nil, ha, hb] using e
    have hw := (AluOp.gives_flt_none (o := op) (sat := false) (xs := [a,b]) e').mp h
    have hw' := (AluOp.gives_flt_none (o := op) (sat := false) (xs := [a',b']) e).mp h'
    exact (ex_nan hw.2).trans (ex_nan hw'.2).symm

private theorem cmp_swap (x y : Ex) : y.cmp x = (x.cmp y).map Ordering.swap := by
  cases x <;> cases y <;> simp only [Ex.cmp,Option.map_none,Option.map_some,Option.some.injEq]
  · rename_i s t; cases s <;> cases t <;> rfl
  · split <;> rfl
  · split <;> rfl
  · rw [min_comm]; exact Std.OrientedCmp.eq_swap

theorem check_positive (q : Nat) :
    (AluOp.fsetp ⟨true,true,false,true⟩ f32 false 1).apply [q,0] =
      if below 0 q then 0 else 1 := by
  change (if (⟨true,true,false,true⟩ : Rel).holds
    ((f32.ex false q).cmp (f32.ex false 0)) then 1 else 0) = _
  unfold below
  rw [cmp_swap (f32.ex false 0) (f32.ex false q)]
  rcases (f32.ex false 0).cmp (f32.ex false q) with _|_|_|_ <;> rfl

theorem check_coin {y cut : Nat} (c : Nat) (h : f32.ex false y = f32.ex false cut) :
    (AluOp.fsetp ⟨false,true,true,true⟩ f32 false 1).apply [c,y] =
      if below c cut then 0 else 1 := by
  change (if (⟨false,true,true,true⟩ : Rel).holds
    ((f32.ex false c).cmp (f32.ex false y)) then 1 else 0) = _
  unfold below
  rw [h]
  rcases (f32.ex false c).cmp (f32.ex false cut) with _|_|_|_ <;> rfl

/-- The host bound uses ord, so in particular it allows negative zero. -/
private theorem threshold_num {s : Nat} (hs : f32.ord s ∈ Set.Icc 0 0x3f800000) :
    (f32.ex false s).fin := by
  have h : s % 2^31 ≤ 0x3f800000 := by
    change (if s / 2^31 % 2 = 1 then -((s % 2^31 : Nat) : ℤ) else ((s % 2^31 : Nat) : ℤ))
      ∈ Set.Icc 0 0x3f800000 at hs
    rw [Set.mem_Icc] at hs
    split at hs <;> omega
  have he := Fmt.ex_fields (f := f32) (x := s) (s := decide (s / 2^31 % 2 = 1))
    (e := s%2^31 / 2^23) (r := s%2^23) (.inr (.inr rfl))
    (by change _ < 255; omega) (by change _ < 2^23; omega)
    (by change s%2^32 = (if decide (s / 2^31 % 2 = 1) then 2^31 else 0) +
          (s%2^31/2^23*2^23+s%2^23)
        split <;> simp only [decide_eq_true_eq] at * <;> omega)
  rw [he]; rfl

theorem check_single {q s : Nat} (hs : f32.ord s ∈ Set.Icc 0 0x3f800000)
    (hq : below 0 q) :
    (AluOp.fsetp ⟨true,false,false,true⟩ f32 false 1).apply [q,s] =
      if below q s then 1 else 0 := by
  change (if (⟨true,false,false,true⟩ : Rel).holds
    ((f32.ex false q).cmp (f32.ex false s)) then 1 else 0) = _
  have ht := threshold_num hs
  have he : (f32.ex false q).cmp (f32.ex false s) ≠ none := by
    unfold below at hq
    cases h₁ : f32.ex false q <;> cases h₂ : f32.ex false s <;>
      rw [h₁] at hq <;> rw [h₂] at ht <;> first | contradiction | simp [Ex.cmp]
  unfold below
  rcases h : (f32.ex false q).cmp (f32.ex false s) with _|_|_|_ <;>
    first | contradiction | rfl

theorem reject_bit (q s c y : Nat) :
    (AluOp.and 1).apply [if below q s then 1 else 0, if below c y then 0 else 1] =
      if below c y || !below q s then 0 else 1 := by
  cases below q s <;> cases below c y <;> rfl

end Lachesis.SpeculativeTree.Loop
