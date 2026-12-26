import Kernels.Adam.Claim
import Kernels.Adam.Output.Memory
import Kernels.Adam.Output.Estimate

/-!
# What one launch of FusedAdam computes, and how exactly

In every complete execution of every launch that `Contract` admits (`Results`):

* **Nothing else is written** (`Confined`): each write is of the parameter or a moment of an element that the launch was given.
* **Each such element that meets `Values` ends near the exact update.** Its parameter and its two moments each end as one finite FP32 word, within `Φ` of `ideal`. An element that misses `Values` spoils no other.

**The exact update** (`ideal`) is Adam's formula over the reals, on the element's four FP32 words and the launch's seven FP32 scalars. With `h = g` in AdamW and `h = g + decay * p` in L2,

    m' = β₁ m + (1 - β₁) h        v' = β₂ v + (1 - β₂) h²        u = (m' / c₁) / (√(v' / c₂) + ε)

and the new parameter is `p - rate * (u + decay * p)` in AdamW, `p - rate * u` in L2. `c₁` and `c₂` are the bias corrections as the host rounded them.

**The bound** (`Φ`, computed by `Expr.estimate`, `Output/Estimate.lean`) follows the element's own numbers through the kernel's operations. Each rounding adds `2⁻²⁴` of the size there, an approximate division `6 * 2⁻²⁴`, an approximate square root `4 * 2⁻²⁴`, and since the kernel flushes numbers near 0, each operand adds `2⁻¹²⁶` and each result `2⁻¹²⁴`.

**At ordinary training values it is small beside the step.** Rate 10⁻³, β 0.9 and 0.999, ε 10⁻⁸, decay 0.01, first step, both moments zero, parameter 0.02, gradient 10⁻⁴, in either mode: the parameter moves by about 10⁻³, and its bound is at most 3.2 * 10⁻⁹, less than two units in its last place; each moment's is at most `2⁻²¹` of the moment (`step_one_bounds`). With all four tensors ones and no decay each bound is at most `2⁻²³` (`sample_bounds`).

**`Values` holds of ordinary elements.** It asks that the element's words and the scalars be finite and that no intermediate leave the range in which the allowances above hold: divisors between `2⁻¹²⁶` and `2¹²⁶`, a root's argument at least `2⁻¹²⁶` or exactly 0, magnitudes up to `2¹²⁰`, before a division `2⁴⁰`, before a root `2³⁹`. In AdamW an ordinary element that has had no gradient (`g` and `v` 0) meets it (`step_one_values` has one). With the scalars above, what misses it is, at the first step, a gradient below about 1.1 * 10⁻¹⁷ but not 0 (where the parameter is 0 or the mode AdamW), or above about 7 * 10⁵; and later, with a gradient of 0, a second moment below about 2 * 10⁻³⁷ but not 0. In L2 the same limits hold of `g + decay * p` in place of the gradient. (These limits are reckoned by a copy of `Expr.estimate`, not proved.)

`output_sample`: launches that meet the contract, in both modes, with every element inside `Values`, have complete runs.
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
      decide ((live mode).lookup (argumentReg mode j) = some (fpArg j))) = true := by decide +kernel

private theorem argument_bank {mode : Nat} (hm : mode < 2) (q : Operand) (hq : 4 ≤ q.index) :
    (bank (live mode))[argumentReg mode q.index]? = some (fpArg q.index) := by
  have h : q.index ∈ [4,5,6,7,8,9,11] := by
    cases q <;> norm_num [Operand.index] at hq
    all_goals decide +kernel
  rw [bank_get]
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp argument_banks _ (List.mem_range.mpr hm)) _ h)

private theorem ElementVisit.scalar_word (v : ElementVisit x start k) (hc : Setup ℓ d)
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

/-- **Nothing else is written**: each write is of the parameter or a moment (list 1, 2 or 3) of an assigned element. -/
def Confined (ℓ : KLaunch) {E : Type} (X : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E) : Prop :=
  ∀ e l, X.Writes e → ¬X.IsInit e → X.In e l →
    ∃ (b : Fin ℓ.nctas) (k : Nat), k < count ℓ b ∧ ∃ j, 0 < j ∧ j < 4 ∧ ∃ fp, bytesAt ℓ (elemAddr ℓ b k j) 4 = some fp ∧ l ∈ fp

/-- **Each element's output is within `Φ` of the exact update, and nothing else is written.** For one assigned element
whose own inputs meet `Values`, each final parameter and moment word is the unique coherence-last word at its address,
finite, and within its absolute radius `Φ` of the exact update `ideal`, both computed from that element's initial words
and the launch's scalars. -/
def Results : Prop := ∀ (ℓ : KLaunch) (d : KDecoded), decodeKernelText text = .ok d → Contract ℓ → ℓ.Admits d →
  ∀ runs, (ℓ.prog d).Issued runs → ∀ (E : Type) (X : Exec _ E), (ℓ.prog d).Executes runs X → X.Admitted →
    (ℓ.prog d).Complete runs → Confined ℓ X ∧ ∀ (b : Fin ℓ.nctas) (k : Nat), k < count ℓ b →
    Values ℓ (initialElement ℓ d b k) →
    let input := initialElement ℓ d b k
    let ref := ideal ℓ input
    let error := Φ ℓ input
    ∃ p m v,
      WordBound X (bytesAt ℓ (elemAddr ℓ b k 1) 4) p ref.p error.p ∧
      WordBound X (bytesAt ℓ (elemAddr ℓ b k 2) 4) m ref.m error.m ∧
      WordBound X (bytesAt ℓ (elemAddr ℓ b k 3) 4) v ref.v error.v

theorem results : Results := by
  intro ℓ d hd host had runs hr E X hx ha hcomplete
  have hc : Setup ℓ d := ⟨host, had⟩
  have dec := Decoded.of hd
  obtain ⟨hp,calm,hw,_⟩ := dec.2.2.2
  obtain ⟨hinputs,hsep,-,-⟩ := private_execution (Own ℓ) (bound ℓ)
    hc.admits hp.2.2.2 hp.2.1 calm hw (fun _ _ _ => Own.unique hc) (fun _ _ => Own.not_param)
    (fun _ => thread hc dec) hcomplete.valid hr.1 (fun _ => List.prefix_refl _) hx ha
  refine ⟨fun e l hw hi hl => ?_,fun b k hk hv => ?_⟩
  · obtain ⟨u,pos,_,_,fp,_,hh,he,-⟩ := hsep.write hx hw hi
    obtain ⟨x,hx'⟩ := complete_tape (t := u) dec hcomplete
    obtain ⟨entry,hentry,_,hcalls,hvisits⟩ := checked_entry (x := x) hd hc (hinputs u) hx'
    have hlo : 0 + entry.log.length ≤ pos := by
      by_contra h
      exact entry_no_write hc hp (tape_final x dec) hentry hcalls (by omega) hh
    obtain ⟨a,-,ha,j,h0,h4,hf⟩ := hvisits.write_range (by omega) hh hc hp
    exact ⟨u.1,a,ha,j,h0,h4,fp,hf,by simpa [Exec.In,Exec.fp,Ev.fp,he] using hl⟩
  have ht : ℓ.nthreads = 512 := by simp [KLaunch.nthreads,hc.block]
  let t : Fin ℓ.nctas × Fin ℓ.nthreads := ⟨b,⟨k%512,by omega⟩⟩
  have hmod : k%512 = t.2.val := rfl
  obtain ⟨x,he⟩ := complete_tape (t := t) dec hcomplete
  obtain ⟨entry,hentry,_,hcalls,hvisits⟩ := checked_entry (x := x) hd hc (hinputs t) he
  obtain ⟨visit⟩ := hvisits.element hc hp (Nat.zero_le _) hk hmod
  have noEntry {pos stage index fp w} (h : pos < entry.log.length) :
      (pos,stage,index,Ev.acc ⟨fp,.write .weak w⟩) ∉ positions (runs t) :=
    entry_no_write hc hp (tape_final x dec) hentry hcalls h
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
#print axioms results
#print axioms WordBound.relative

/-! ## The numeric premises hold on B300 launches

The tensors contain all ones or all zeros. Both samples use unit bias corrections and zero decay.
-/

set_option maxRecDepth 4096

private theorem sample_holds (adamw : Bool) {word : Nat} {d : KDecoded} (hc : Setup (sample adamw word 0) d)
    (b : Fin (sample adamw word 0).nctas) {k j : Nat} (hk : k < count (sample adamw word 0) b) (hj : j < 4) :
    (sample adamw word 0).Holds (elemAddr (sample adamw word 0) b k j) 4 word := by
  let ℓ := sample adamw word 0
  have bounds := hc.bounds b
  obtain ⟨hal, A, hA, lo, hi, _⟩ := hc.tensors _ (hc.used b) j hj
  have hA' : A = ℓ.allocs[0]'(by exact Nat.zero_lt_one) := by
    simpa only [ℓ,sample,List.mem_singleton,List.getElem_cons_zero] using hA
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

private theorem sample_words (adamw : Bool) {word : Nat} (hw : word < 2^32)
    {d : KDecoded} (hc : Setup (sample adamw word 0) d)
    (b : Fin (sample adamw word 0).nctas) {k : Nat} (hk : k < count (sample adamw word 0) b) :
    initialElement (sample adamw word 0) d b k = ⟨⟨word,word,word⟩,word⟩ := by
  have h j (hj : j < 4) := initialWord_of_holds hc.admits
    (sample_holds adamw hc b hk hj) hw
  simp only [initialElement,h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide)]

/-- In both modes, each assigned element of the nonzero and zero samples meets the numeric premises. -/
theorem output_sample (adamw unit : Bool) :
    let w := if unit then 0x3f800000 else 0
    let ℓ := sample adamw w 0
    Setup ℓ text.program ∧ Realizable (ℓ.prog text.program) ∧
      ∀ (b : Fin ℓ.nctas) k, k < count ℓ b →
        Values ℓ (initialElement ℓ text.program b k) ∧ initialElement ℓ text.program b k = ⟨⟨w,w,w⟩,w⟩ := by
  let w := if unit then 0x3f800000 else 0
  have hc : Setup (sample adamw w 0) text.program := by
    refine ⟨sample_contract, KLaunch.admits_of_check ?_⟩
    cases unit <;> cases adamw <;> decide +kernel
  have hv : Values (sample adamw w 0) ⟨⟨w,w,w⟩,w⟩ := by
    apply Values.of_check
    cases unit <;> cases adamw <;> decide +kernel
  refine ⟨hc,realizable text.decoded hc,fun b k hk => ?_⟩
  have he := sample_words adamw (by cases unit <;> decide +kernel : w < 2^32) hc b hk
  exact ⟨he.symm ▸ hv,he⟩

private theorem sample_budget (adamw : Bool) {j : Nat} (hj : j < 3) :
    let f := operandWord (sample adamw 0x3f800000 0) ⟨⟨0x3f800000,0x3f800000,0x3f800000⟩,0x3f800000⟩
    let e := (outputExpr ((sample adamw 0x3f800000 0).arg 10) j).estimate f
    e.radius ≤ 1/2^23 ∧ 1/2 ≤ |e.value| := by
  let f := operandWord (sample adamw 0x3f800000 0) ⟨⟨0x3f800000,0x3f800000,0x3f800000⟩,0x3f800000⟩
  let a := outputExpr ((sample adamw 0x3f800000 0).arg 10) j
  let q := a.rationalEstimate f
  let acceptable j :=
    let q := (outputExpr ((sample adamw 0x3f800000 0).arg 10) j).rationalEstimate f
    @decide q.domain q.decision && decide (q.radius ≤ 1/2^23 ∧ 1/2 ≤ |q.value|)
  have h : (List.range 3).all acceptable = true := by
    cases adamw <;> decide +kernel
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

/-- The nonzero sample in each mode has a uniform absolute error budget of at most one part in 2^23.
Its exact outputs have magnitude at least one half, giving a relative error budget of 2^-22. -/
theorem sample_bounds (adamw : Bool) :
    let ℓ := sample adamw 0x3f800000 0
    let z : Element Nat := ⟨⟨0x3f800000,0x3f800000,0x3f800000⟩,0x3f800000⟩
    let B := Φ ℓ z
    let y := ideal ℓ z
    B.p ≤ 1/2^23 ∧ B.m ≤ 1/2^23 ∧ B.v ≤ 1/2^23 ∧
      1/2 ≤ |y.p| ∧ 1/2 ≤ |y.m| ∧ 1/2 ≤ |y.v| := by
  let ℓ := sample adamw 0x3f800000 0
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

/-- A training's first step, in either mode: rate 10⁻³, β 0.9 and 0.999, ε 10⁻⁸, decay 0.01, and the host's two bias corrections for step 1. -/
def stepOne (adamw : Bool) : KLaunch :=
  let ℓ := sample adamw 0 0
  { ℓ with args := ((ℓ.args.set 6 0x3dccccd0).set 7 0x3a831200).set 11 0x3c23d70a }

/-- Its element of parameter 0.02 and gradient 10⁻⁴, both moments zero. -/
def ordinary : Element Nat := ⟨⟨0x3ca3d70a,0,0⟩,0x38d1b717⟩

/-- **At ordinary training values the bound is small beside the step.** The parameter moves by about 10⁻³, and its bound is 3.2·10⁻⁹; each moment's is at most 2⁻²¹ of the moment. -/
theorem step_one_bounds (adamw : Bool) :
    let ℓ := stepOne adamw
    let B := Φ ℓ ordinary
    let y := ideal ℓ ordinary
    Values ℓ ordinary ∧ B.p ≤ 32/10^10 ∧ 999/10^6 ≤ |y.p - real32 ordinary.p| ∧ B.m ≤ |y.m|/2^21 ∧ B.v ≤ |y.v|/2^21 := by
  let ℓ := stepOne adamw
  let f := operandWord ℓ ordinary
  let q j := (outputExpr (ℓ.arg 10) j).rationalEstimate f
  have hcheck : Values.check ℓ ordinary = true := by cases adamw <;> decide +kernel
  have hn : (q 0).radius ≤ 32/10^10 ∧ 999/10^6 ≤ |(q 0).value - (f32.ex false ordinary.p).toRat| ∧
      (q 1).radius ≤ |(q 1).value|/2^21 ∧ (q 2).radius ≤ |(q 2).value|/2^21 := by cases adamw <;> decide +kernel
  have sound j (hj : j < 3) : ((q j).value : ℝ) = ((outputExpr (ℓ.arg 10) j).estimate f).value ∧
      ((q j).radius : ℝ) = ((outputExpr (ℓ.arg 10) j).estimate f).radius :=
    have h := Expr.rationalEstimate_sound f (outputExpr (ℓ.arg 10) j)
      (@of_decide_eq_true _ (q j).decision (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hcheck).2 j (List.mem_range.mpr hj)))
    ⟨h.1,h.2.1⟩
  obtain ⟨h0,h0',h1,h2⟩ := hn
  obtain ⟨p,p'⟩ := sound 0 (by decide)
  obtain ⟨m,m'⟩ := sound 1 (by decide)
  obtain ⟨v,v'⟩ := sound 2 (by decide)
  rw [Expr.estimate_value] at p m v
  have r := expressions_real (ℓ.arg 10 != 0) settingsExpr elementExpr (real32 ∘ f)
  change _ = ideal ℓ ordinary at r
  dsimp only
  rw [← r]
  change Values ℓ ordinary ∧ ((outputExpr (ℓ.arg 10) 0).estimate f).radius ≤ _ ∧
    _ ≤ |(outputExpr (ℓ.arg 10) 0).real (real32 ∘ f) - _| ∧
    ((outputExpr (ℓ.arg 10) 1).estimate f).radius ≤ |(outputExpr (ℓ.arg 10) 1).real (real32 ∘ f)|/_ ∧
    ((outputExpr (ℓ.arg 10) 2).estimate f).radius ≤ |(outputExpr (ℓ.arg 10) 2).real (real32 ∘ f)|/_
  rw [← p,← p',← m,← m',← v,← v']
  exact ⟨Values.of_check hcheck,((Rat.cast_le (K := ℝ)).mpr h0).trans_eq (by norm_num),
    (by norm_num : (999/10^6 : ℝ) = ((999/10^6 : ℚ) : ℝ)).trans_le
      (((Rat.cast_le (K := ℝ)).mpr h0').trans_eq (by rw [Rat.cast_abs,Rat.cast_sub]; rfl)),
    by exact_mod_cast h1,by exact_mod_cast h2⟩

/-- The same step with gradient 10⁻³ or none: an element that has had no gradient meets the premises too. -/
theorem step_one_values (nonzero : Bool) : Values (stepOne true) { ordinary with g := if nonzero then 0x3a83126f else 0 } := by
  apply Values.of_check
  cases nonzero <;> decide +kernel

#print axioms output_sample
#print axioms sample_bounds
#print axioms step_one_bounds
#print axioms step_one_values

end Lachesis.Adam
