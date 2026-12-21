import Proofs.AdamW.Output

/-!
# Unit and zero inputs in admitted samples

The unit and zero launches each have one full chunk and two tails, use unit bias corrections and zero decay, and have a proof in both modes. The unit sample checks the error budgets. The zero sample exercises the exact-zero square-root case. The step-1 example checks the numeric premises with the host corrections for that step.
-/

namespace Lachesis.Adam

open Front Flow
open Lachesis.Float

set_option maxRecDepth 4096

def valueSample (adamw : Bool) (word : Nat := 0x3f800000) : KLaunch := sample adamw word 0

private theorem valueSample_check : (decodeKernelText text).toOption.any
    (fun d => ((valueSample false).checkAdmits d && (valueSample true).checkAdmits d) &&
      ((valueSample false 0).checkAdmits d && (valueSample true 0).checkAdmits d)) = true := by native_decide

private theorem valueSample_contract (adamw unit : Bool) :
    ∃ d, decodeKernelText text = .ok d ∧ Contract (valueSample adamw (if unit then 0x3f800000 else 0)) d := by
  have h := valueSample_check
  cases hd : decodeKernelText text with
  | error e => rw [hd] at h; contradiction
  | ok d =>
    rw [hd] at h
    obtain ⟨hunit,hzero⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hl,hw⟩ := Bool.and_eq_true_iff.mp hunit
    obtain ⟨hzl,hzw⟩ := Bool.and_eq_true_iff.mp hzero
    have had : (valueSample adamw (if unit then 0x3f800000 else 0)).checkAdmits d = true := by
      cases unit <;> cases adamw
      · exact hzl
      · exact hzw
      · exact hl
      · exact hw
    exact ⟨d,rfl,sample_contract (adamw := adamw) (word := if unit then 0x3f800000 else 0) (decay := 0) had⟩

private theorem valueSample_holds (adamw : Bool) {word : Nat} {d : KDecoded} (hc : Contract (valueSample adamw word) d)
    (b : Fin (valueSample adamw word).nctas) {k j : Nat} (hk : k < count (valueSample adamw word) b) (hj : j < 4) :
    (valueSample adamw word).Holds (elemAddr (valueSample adamw word) b k j) 4 word := by
  let ℓ := valueSample adamw word
  have bounds := hc.bounds b
  obtain ⟨hal, A, hA, lo, hi, _⟩ := hc.tensors _ (hc.used b) j hj
  have hA' : A = ℓ.allocs[0]'(by exact Nat.zero_lt_one) := by
    simpa only [ℓ,valueSample,sample,List.mem_singleton,List.getElem_cons_zero] using hA
  subst A
  refine ⟨_,hA,?_,?_,?_⟩
  · unfold elemAddr
    omega
  · unfold elemAddr
    omega
  · intro i hi'
    have hmod : (elemAddr ℓ b k j - 2^32 + i)%4 = i := by
      dsimp only [elemAddr,ℓ]
      have hlo : 2^32 ≤ ptr ℓ (slot ℓ b) j := lo
      omega
    change some (word / 256^((elemAddr ℓ b k j-2^32+i)%4) % 256) = some (word / 256^i % 256)
    rw [hmod]

private theorem valueSample_words (adamw : Bool) {word : Nat} (hw : word < 2^32)
    {d : KDecoded} (hc : Contract (valueSample adamw word) d)
    (b : Fin (valueSample adamw word).nctas) {k : Nat} (hk : k < count (valueSample adamw word) b) :
    initialElement (valueSample adamw word) d b k = ⟨⟨word,word,word⟩,word⟩ := by
  have h j (hj : j < 4) := initialWord_of_holds hc.admits
    (valueSample_holds adamw hc b hk hj) hw
  simp only [initialElement,h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide)]

private theorem sample_budget (adamw : Bool) {j : Nat} (hj : j < 3) :
    let f := operandWord (valueSample adamw) ⟨⟨0x3f800000,0x3f800000,0x3f800000⟩,0x3f800000⟩
    let e := (outputExpr ((valueSample adamw).arg 10) j).estimate f
    e.radius ≤ 1/2^23 ∧ 1/2 ≤ |e.value| := by
  let f := operandWord (valueSample adamw) ⟨⟨0x3f800000,0x3f800000,0x3f800000⟩,0x3f800000⟩
  let a := outputExpr ((valueSample adamw).arg 10) j
  let q := a.rationalEstimate f
  let acceptable j :=
    let q := (outputExpr ((valueSample adamw).arg 10) j).rationalEstimate f
    @decide q.domain q.decision && decide (q.radius ≤ 1/2^23 ∧ 1/2 ≤ |q.value|)
  have h : (List.range 3).all acceptable = true := by
    cases adamw <;> native_decide
  obtain ⟨hd,hb⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h j (List.mem_range.mpr hj))
  obtain ⟨hrad,hval⟩ : q.radius ≤ 1/2^23 ∧ 1/2 ≤ |q.value| := of_decide_eq_true hb
  obtain ⟨hvalue,hradius,_⟩ := Expr.rationalEstimate_sound f a (@of_decide_eq_true _ q.decision hd)
  change (a.estimate f).radius ≤ 1/2^23 ∧ 1/2 ≤ |(a.estimate f).value|
  rw [← hradius, ← hvalue, ← Rat.cast_abs]
  refine ⟨?_,?_⟩
  · simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_one] using
      (Rat.cast_le (K := ℝ)).mpr hrad
  · simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] using
      (Rat.cast_le (K := ℝ)).mpr hval

theorem valueSample_values (adamw : Bool) {d : KDecoded} (hc : Contract (valueSample adamw) d)
    (b : Fin (valueSample adamw).nctas) {k : Nat} (hk : k < count (valueSample adamw) b) :
    Values (valueSample adamw) (initialElement (valueSample adamw) d b k) := by
  rw [valueSample_words adamw (by decide) hc b hk]
  apply Values.of_check
  cases adamw <;> native_decide

/-- The nonzero sample in each mode has a uniform absolute error budget of at most one part in 2^23.
Its exact outputs have magnitude at least one half, giving a relative error budget of 2^-22. -/
theorem valueSample_bounds (adamw : Bool) :
    let ℓ := valueSample adamw
    let z : Element Nat := ⟨⟨0x3f800000,0x3f800000,0x3f800000⟩,0x3f800000⟩
    let B := Φ ℓ z
    let y := ideal ℓ z
    B.p ≤ 1/2^23 ∧ B.m ≤ 1/2^23 ∧ B.v ≤ 1/2^23 ∧
      1/2 ≤ |y.p| ∧ 1/2 ≤ |y.m| ∧ 1/2 ≤ |y.v| := by
  let ℓ := valueSample adamw
  let z : Element Nat := ⟨⟨0x3f800000,0x3f800000,0x3f800000⟩,0x3f800000⟩
  let f := real32 ∘ operandWord ℓ z
  have r := expressions_real (ℓ.arg 10 != 0) settingsExpr elementExpr f
  change _ = ideal ℓ z at r
  have p := sample_budget adamw (j := 0) (by decide)
  have m := sample_budget adamw (j := 1) (by decide)
  have v := sample_budget adamw (j := 2) (by decide)
  change (Φ ℓ z).p ≤ 1/2^23 ∧ (Φ ℓ z).m ≤ 1/2^23 ∧ (Φ ℓ z).v ≤ 1/2^23 ∧ _
  refine ⟨p.1,m.1,v.1,?_⟩
  rw [← r]
  exact ⟨by simpa only [Expr.estimate_value,outputExpr,ℓ,z,f,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some] using p.2,
    by simpa only [Expr.estimate_value,outputExpr,ℓ,z,f,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some] using m.2,
    by simpa only [Expr.estimate_value,outputExpr,ℓ,z,f,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some] using v.2⟩

/-- Each mode has an admitted launch of nonzero tensor inputs in the numeric domain, with a complete admitted execution. -/
theorem output_sample (adamw : Bool) :
    let ℓ := valueSample adamw
    ∃ d, decodeKernelText text = .ok d ∧ Contract ℓ d ∧
      (∀ (b : Fin ℓ.nctas) k, k < count ℓ b → Values ℓ (initialElement ℓ d b k) ∧
        initialElement ℓ d b k = ⟨⟨0x3f800000,0x3f800000,0x3f800000⟩,0x3f800000⟩) ∧
      Realizable (ℓ.prog d) := by
  obtain ⟨d,hd,hc⟩ := valueSample_contract adamw true
  exact ⟨d,hd,hc,fun b _ hk => ⟨valueSample_values adamw hc b hk,
    valueSample_words adamw (by decide) hc b hk⟩,realizable hd hc⟩

private theorem zeroSample_values (adamw : Bool) : Values (valueSample adamw 0) ⟨⟨0,0,0⟩,0⟩ := by
  apply Values.of_check
  cases adamw <;> native_decide

/-- Zero gradients and moments satisfy the numeric premises in both modes with zero decay. -/
theorem output_zero_sample (adamw : Bool) :
    let ℓ := valueSample adamw 0
    ∃ d, decodeKernelText text = .ok d ∧ Contract ℓ d ∧
      (∀ (b : Fin ℓ.nctas) k, k < count ℓ b → Values ℓ (initialElement ℓ d b k) ∧
        initialElement ℓ d b k = ⟨⟨0,0,0⟩,0⟩) ∧
      Realizable (ℓ.prog d) := by
  obtain ⟨d,hd,hc⟩ := valueSample_contract adamw false
  refine ⟨d,hd,hc,fun b _ hk => ?_,realizable hd hc⟩
  have h := valueSample_words adamw (by decide) hc b hk
  exact ⟨h.symm ▸ zeroSample_values adamw,h⟩

/-- The check accepts the worked AdamW step with zero previous moments, both with and without a gradient. -/
theorem step_one_values (nonzero : Bool) :
    let ℓ := valueSample true 0
    let ℓ := { ℓ with args := ((ℓ.args.set 6 0x3dccccd0).set 7 0x3a831200).set 11 0x3c23d70a }
    let a : Element Nat := ⟨⟨0x3ca3d70a,0,0⟩,if nonzero then 0x3a83126f else 0⟩
    Values ℓ a := by
  apply Values.of_check
  cases nonzero <;> native_decide

#print axioms valueSample_values
#print axioms valueSample_bounds
#print axioms output_sample
#print axioms output_zero_sample
#print axioms step_one_values

end Lachesis.Adam
