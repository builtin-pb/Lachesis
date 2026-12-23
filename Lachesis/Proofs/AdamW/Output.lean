import Proofs.AdamW.Theorem
import Proofs.AdamW.Output.Memory
import Proofs.AdamW.Output.Estimate

/-!
# Transformer Engine's FusedAdam: each element's output within an explicit error of the exact update

**What is proved.** `output`: in every complete admitted execution of a launch the contract admits, for each element
the launch assigns whose own inputs meet `Values`, the final parameter, first-moment and second-moment words are each
the unique coherence-last word at their address, finite, and within an absolute radius `Φ` of the exact update
`ideal`. The premise is per element: a bad input elsewhere does not void this element's guarantee. It covers the
edited fast-math PTX (`Proofs/AdamW/Theorem.lean`) in AdamW and L2 modes.

**The reference.** `ideal` evaluates the update in exact real arithmetic on the element's four initial FP32 words
(`initialElement`: its gradient, parameter and two moments as the launch's memory holds them) and the seven FP32
scalars the host passes, including its already rounded bias corrections 1 − βᵗ, or 1 when bias correction is off.
`Output/Reference.lean` maps it to the source and PTX lines.

**The radius.** `Φ` propagates absolute error radii through the update from the element's inputs. Each operation
charges a relative allowance against its propagated magnitude, 2⁻²⁴ for round-to-nearest arithmetic, 6·2⁻²⁴ for
`div.approx` and 4·2⁻²⁴ for `sqrt.approx`, plus absolute allowances of 2⁻¹²⁶ per input flush and 2⁻¹²⁴ for rounding
and result flush. The approximate allowances use PTX's two-ulp division bound (S:12210–12213) and 2⁻²³ relative
square-root bound (S:12879–12880), with signed zero as PTX's table gives it (S:12897–12903). `step_one_values` in
`Output/Sample.lean` shows that an AdamW step-1 element with p ≈ 0.02, g ≈ 10⁻³, zero moments, β₁ ≈ 0.9, β₂ ≈
0.999, ε ≈ 10⁻⁸, learning rate ≈ 10⁻³ and decay ≈ 0.01 meets `Values`; evaluating `Φ` there gives a parameter radius
of about 3.0·10⁻⁹, or 1.6·10⁻⁷ relative to the reference (a computation, not a stated theorem).

**The premises** (`Values`, on this element's four words and the shared scalars only). `Values.finite`: no NaN or
infinity among them. `Values.domain`: every operation stays where its allowance holds. Each propagated divisor
interval lies within [2⁻¹²⁶, 2¹²⁶], each square-root operand interval after input flush lies at or above 2⁻¹²⁶ (or the
real operand and the flushed FP32 operand are both certified zero, where the reference denominator is ε), and
propagated intermediates stay within 2¹²⁰ for add, subtract, multiply and FMA, 2⁴⁰ for division and 2³⁹ for the root.
Because the test is on propagated intervals, it excludes negative root operands and can also exclude tiny positive
corrected second moments well above the smallest normal: for example, with zero initial moments, g ≈ 10⁻¹⁷ (v̂ ≈
10⁻³⁴) fails it and g ≈ 10⁻¹⁶ passes. Such elements, early in training on a coordinate with a tiny gradient, get no
error claim.

**Checking the premises.** `Values.check ℓ (initialElement ℓ d b k)` decides them by exact rational interval
arithmetic, and `Values.of_check` turns `true` into `Values`. The check needs each reference square root to be
rational, so `false` is inconclusive: for example, an ordinary step-2 element (g ≈ 9·10⁻⁴, m ≈ 10⁻⁴, v ≈ 10⁻⁹)
fails it because its root is irrational, though interval evaluation keeps it within the domain. `Output/Sample.lean`
certifies sample launches this way; with unit tensor inputs and bias corrections and zero decay, the three radii are
at most 2⁻²³ ≈ 1.2·10⁻⁷ against outputs of magnitude at least ½, in both modes (`valueSample_bounds`).
-/

namespace Lachesis.Adam

open Front Flow
open Lachesis.Float (f32)

def Element.word (a : Element Nat) (j : Nat) : Nat := [a.g,a.p,a.m,a.v][j]?.getD 0

def operandWord (ℓ : KLaunch) (a : Element Nat) (q : Operand) : Nat :=
  if q.index < 4 then a.word q.index else (ℓ.arg q.index).field 0 4

private def trees (ℓ : KLaunch) : Updated (Expr Operand) :=
  expressions (ℓ.arg 10 != 0) settingsExpr elementExpr

/-- The real update on the four initial tensor words and seven FP32 scalar words, including the host-rounded bias corrections. -/
noncomputable def ideal (ℓ : KLaunch) (a : Element Nat) : Updated ℝ :=
  let f := real32 ∘ operandWord ℓ a
  reference (ℓ.arg 10 != 0) (settingsExpr.map (Expr.real f)) (elementExpr.map (Expr.real f))

/-- The three absolute error budgets, in parameter, first-moment and second-moment order. -/
noncomputable def Φ (ℓ : KLaunch) (a : Element Nat) : Updated ℝ :=
  let f := operandWord ℓ a
  let y := trees ℓ
  ⟨(y.p.estimate f).radius,(y.m.estimate f).radius,(y.v.estimate f).radius⟩

/-- The numeric premises on one element's four words and the launch's scalars: all finite, and every operation of
the update within the range where its error allowance holds. -/
structure Values (ℓ : KLaunch) (input : Element Nat) : Prop where
  finite : ∀ q, (f32.ex false (operandWord ℓ input q)).fin = true
  domain : ∀ j < 3, ((outputExpr (ℓ.arg 10) j).estimate (operandWord ℓ input)).domain

private instance : Fintype Operand := derive_fintype% Operand

/-- A decidable sufficient check for the numeric premises. It needs each reference square root to be rational, so
`false` is inconclusive. -/
def Values.check (ℓ : KLaunch) (input : Element Nat) : Bool :=
  let f := operandWord ℓ input
  decide (∀ q, (f32.ex false (f q)).fin = true) &&
    (List.range 3).all fun j =>
      let e := (outputExpr (ℓ.arg 10) j).rationalEstimate f
      @decide e.domain e.decision

theorem Values.of_check {ℓ : KLaunch} {input : Element Nat} (h : Values.check ℓ input = true) :
    Values ℓ input := by
  obtain ⟨hfinite,hdomain⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨of_decide_eq_true hfinite, fun j hj => ?_⟩
  have he := List.all_eq_true.mp hdomain j (List.mem_range.mpr hj)
  let e := outputExpr (ℓ.arg 10) j
  let f := operandWord ℓ input
  exact (e.rationalEstimate_sound f (@of_decide_eq_true _ (e.rationalEstimate f).decision he)).2.2

/-- A unique coherence-last word at the element's footprint, with finiteness and an absolute error bound. -/
def WordBound {I : Ids} [I.One] {E : Type} (X : Exec I E) (bytes : Option (List I.Loc))
    (word : Nat) (ref bound : ℝ) : Prop :=
  (∃ fp, bytes = some fp ∧ ∀ w, Ends X fp w ↔ w = word) ∧
    (f32.ex false word).fin = true ∧ |real32 word - ref| ≤ bound

variable {ℓ : KLaunch} {d : KDecoded} {t : Fin ℓ.nctas × Fin ℓ.nthreads}
  {rs : List (StepOut Loc)} {x : Tape (ℓ.env d t.1 t.2) rs} {start k : Nat}

private theorem argument_banks :
    (List.range 2).all (fun mode => [4,5,6,7,8,9,11].all fun j =>
      decide ((bank (live mode))[argumentReg mode j]? = some (fpArg j))) = true := by
  simp only [getElem?_bank]; decide +kernel

private theorem argument_bank {mode : Nat} (hm : mode < 2) (q : Operand) (hq : 4 ≤ q.index) :
    (bank (live mode))[argumentReg mode q.index]? = some (fpArg q.index) := by
  have h : q.index ∈ [4,5,6,7,8,9,11] := by
    cases q <;> norm_num [Operand.index] at hq
    all_goals decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp argument_banks _ (List.mem_range.mpr hm)) _ h)

private theorem ElementVisit.scalar_word (v : ElementVisit x start k) (hc : Contract ℓ d)
    (q : Operand) (hq : 4 ≤ q.index) {w : Nat}
    (h : Origin.Gives x v.base
      (leaf (ℓ.arg 10) (pathCode d.body v.visit.path) v.visit.path v.laneIndex q) w) :
    w = (ℓ.arg q.index).field 0 4 := by
  have hlt : ¬q.index < 4 := by omega
  have hr := Origin.gives_source.mp (by simpa only [leaf,ite_eq_right hlt] using h :
    Origin.Gives x v.base (.source 0 (.reg (argumentReg (ℓ.arg 10) q.index))) w)
  obtain ⟨m,hm,hfit⟩ := v.visit.header (argument_bank hc.mode q hq)
  have he : m = w := Option.some.inj (hm.symm.trans (by simpa [TState.val] using hr))
  simp only [fpArg,fits_term] at hfit
  simpa [fpArg,Term.eval,values,hlt,he] using hfit.symm

/-- **Each element's output is within `Φ` of the exact update.** For one assigned element whose own inputs meet
`Values`, each final parameter and moment word is the unique coherence-last word at its address, finite, and within
its absolute radius `Φ` of the exact update `ideal`, both computed from that element's initial words and the launch's
scalars. -/
theorem output {E : Type} {runs : (Fin ℓ.nctas × Fin ℓ.nthreads) → List (StepOut Loc)}
    {X : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
    (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d)
    (hr : (ℓ.prog d).Runs runs) (hcomplete : (ℓ.prog d).Complete runs)
    (hx : (ℓ.prog d).Executes runs X) (ha : X.Admitted)
    (b : Fin ℓ.nctas) {k : Nat} (hk : k < count ℓ b)
    (hv : Values ℓ (initialElement ℓ d b k)) :
    let input := initialElement ℓ d b k
    let ref := ideal ℓ input
    let error := Φ ℓ input
    ∃ p m v,
      WordBound X (bytesAt ℓ (elemAddr ℓ b k 1) 4) p ref.p error.p ∧
      WordBound X (bytesAt ℓ (elemAddr ℓ b k 2) 4) m ref.m error.m ∧
      WordBound X (bytesAt ℓ (elemAddr ℓ b k 3) 4) v ref.v error.v := by
  have dec := Decoded.of hd
  obtain ⟨hp,calm,hw,_⟩ := dec.2.2.2
  obtain ⟨hinputs,hsep,-,-⟩ := private_execution (Own ℓ) (bound ℓ)
    hc.admits hp.2.2.2 hp.2.1 calm hw (fun _ _ _ => Own.unique hc) (fun _ _ => Own.not_param)
    (fun _ => thread hc dec) hr.1 hr.later (fun _ => List.prefix_refl _) hx ha
  have ht : ℓ.nthreads = 512 := by simp [KLaunch.nthreads,hc.block]
  let t : Fin ℓ.nctas × Fin ℓ.nthreads := ⟨b,⟨k%512,by omega⟩⟩
  have hmod : k%512 = t.2.val := rfl
  obtain ⟨x,he⟩ := complete_tape (t := t) dec hr hcomplete
  obtain ⟨entry,hentry,_,hcalls,hvisits⟩ := checked_entry (x := x) hd hc (hinputs t) he
  obtain ⟨visit⟩ := hvisits.element hc hp (Nat.zero_le _) hk hmod
  have noEntry {pos stage index fp w} (h : pos < entry.log.length) :
      (pos,stage,index,Ev.acc ⟨fp,.write .weak w⟩) ∉ positions (runs t) :=
    entry_no_write hc hp hentry hcalls h
  let input := initialElement ℓ d b k
  let f := operandWord ℓ input
  have hown (q : Operand) (w : Nat)
      (h : Origin.Gives x visit.base
        (leaf (ℓ.arg 10) (pathCode d.body visit.visit.path) visit.visit.path visit.laneIndex q) w) :
      w = f q := by
    by_cases hq : q.index < 4
    · have hword : input.word q.index = initialWord ℓ d (elemAddr ℓ b k q.index) := by
        generalize q.index = j at hq ⊢
        interval_cases j <;> rfl
      simpa [f,operandWord,hq,hword] using visit.initial_word hc hx ha hsep (fun h => noEntry h)
        hp hmod q hq h
    · simpa [f,operandWord,hq] using visit.scalar_word hc q (by omega) h
  have boundAt (j : Nat) (hj : j < 3) :
      ∃ w, WordBound X (bytesAt ℓ (elemAddr ℓ b k (j+1)) 4) w
        ((outputExpr (ℓ.arg 10) j).real (real32 ∘ f))
        ((outputExpr (ℓ.arg 10) j).estimate f).radius := by
    obtain ⟨fp,w,hfp,hfinal,hgive⟩ :=
      visit.final_word hc hx ha hsep (fun h => noEntry h) hp hmod hj
    obtain ⟨hfin,hbound,_⟩ := Expr.error f _ _ hown hv.finite (hv.domain _ hj) hgive
    refine ⟨w%2^32,⟨fp,hfp,hfinal⟩,?_,?_⟩
    · simpa only [Float.f32_ex_mod] using hfin
    · simpa only [Estimate.Encloses,Expr.estimate_value,real32,Float.f32_ex_mod] using hbound
  have ref := expressions_real (ℓ.arg 10 != 0) settingsExpr elementExpr (real32 ∘ f)
  change (⟨(trees ℓ).p.real _,(trees ℓ).m.real _,(trees ℓ).v.real _⟩ : Updated ℝ) = ideal ℓ input at ref
  obtain ⟨p,hp⟩ := boundAt 0 (by decide)
  obtain ⟨m,hm⟩ := boundAt 1 (by decide)
  obtain ⟨v,hv⟩ := boundAt 2 (by decide)
  dsimp only
  rw [show (ideal ℓ input).p = (trees ℓ).p.real (real32 ∘ f) from (congrArg Updated.p ref).symm,
    show (ideal ℓ input).m = (trees ℓ).m.real (real32 ∘ f) from (congrArg Updated.m ref).symm,
    show (ideal ℓ input).v = (trees ℓ).v.real (real32 ∘ f) from (congrArg Updated.v ref).symm]
  exact ⟨p,m,v,hp,hm,hv⟩

/-- On any range with absolute radius at most `U` and reference magnitude at least `L > 0`, the uniform relative
error is at most `U / L`. The magnitude floor is needed where the update nearly cancels. -/
theorem WordBound.relative {I : Ids} [I.One] {E : Type} {X : Exec I E} {bytes : Option (List I.Loc)}
    {w : Nat} {ref radius L U : ℝ} (h : WordBound X bytes w ref radius)
    (hl : 0 < L) (hfloor : L ≤ |ref|) (hcap : radius ≤ U) :
    |real32 w - ref| / |ref| ≤ U / L :=
  (div_le_div_of_nonneg_right (h.2.2.trans hcap) (abs_nonneg ref)).trans
    (div_le_div_of_nonneg_left ((abs_nonneg _).trans (h.2.2.trans hcap)) hl hfloor)

#print axioms Values.of_check
#print axioms output
#print axioms WordBound.relative

end Lachesis.Adam
