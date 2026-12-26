import Kernels.GemmFp4.Elements
import Kernels.GemmFp4.FinalWidth

/-!
# What the product computes, proved

The statement's words are in `Target.lean` and `Bound.lean`; this is what they say of every complete run of a launch that `Contract` admits.

**Each number is the kernel's own sum, scaled** (`Output`). Element (i, j) of the result is, by the tensor cores' arithmetic, the running sum over the K terms of row i of A with row j of B, each number with the scale of its sixteen, 64 terms at a time; then one multiplication by alpha in single precision, and one rounding to bf16. The statement follows every byte of every product's operands back to the inputs, or to the zeros that pad a tile over the edge. The kernel writes nothing else in global memory. This asks nothing of what the inputs hold.

**It lies near the exact number** (`Within`), where the inputs are written before the launch begins (`Settled`), alpha is finite and no scale is a NaN, those that the quantizer writes as padding included (`Values`). Let P be the exact sum of the element's K terms, and S the sum of their sizes, each scale that is not zero but below 2⁻⁶ counted as 2⁻⁶. If |alpha| S is at most 2¹²⁰, the element is finite and within

    (2⁻⁸ + 2⁻²³) |alpha P| + 5 ⌈K/256⌉ 2⁻²³ |alpha| S + 2⁻¹³³

of alpha P. Where the terms nearly cancel, that can be more than the number itself; `host.md` has what it amounts to on random rows. It is a bound on the product of the 4-bit matrices as given: the error of quantizing them is not in it.

**How it is proved.**
1. *Where a sum comes from.* `Used.source` finds the fill of a stage that a product reads; with the order of the writes to each cell of Tensor Memory, `sums_all` follows every product back through the sums before it, its operands and its scales.
2. *Where an element comes from.* `Elements.origin` finds the tile, the strip and the lane that make it, `load_source` the last product before its load, `half_word` the packed arithmetic, and `shipped` its bytes' way through shared memory to the last write of the result. The lanes that copy one byte copy the same one.
3. *How far it is.* `computed` gives those sources their numbers, `Origin.ends` the element's last word, and `Numeric.close` adds up the roundings.
-/

namespace Lachesis.GemmFp4
open Front Numeric

theorem widths {ℓ : KLaunch} {runs : Thread ℓ → List (StepOut Loc)}
    {E : Type} {X : Exec (ids (Thread ℓ) Nat Nat Loc) E}
    (a : ℓ.Admits text.program) (h : Contract ℓ text.program) (hr : (ℓ.prog text.program).Runs runs)
    (hx : (ℓ.prog text.program).Executes runs X) (ad : X.Admitted) (valid : ¬X.Invalid)
    {name : E → Name (Thread ℓ) Loc}
    (named : ∀ e, (ℓ.prog text.program).evAt runs (name e) = some ((X.ev e).mapE name))
    (inj : Function.Injective name) (tn : Tenure X name) : Widths X where
  bytes p q m _ num := by
    by_cases cell : Cell q.2
    · exact .inr (fun _ => cell_stays a h hr hx ad named inj tn cell num)
    exact .inl (byte_wide hx cell)
  final _ _ wr here sp := output_once a h hr hx ad wr here sp
  stores _ _ _ _ po wr here num := thread_store a h hr hx ad valid po wr here num
  shared y src := ⟨operand_number valid src,fun _ here =>
    (operand_places a h hr hx ad src here).1 rfl⟩
  cells y use := by
    rcases use with tm | acc
    · exact ⟨operand_number valid tm,fun _ here => (operand_places a h hr hx ad tm here).2 (.inl rfl)⟩
    exact ⟨operand_number valid acc,fun _ here => (operand_places a h hr hx ad acc here).2 (.inr rfl)⟩
  fed w l i fp r _ _ ev _ here := by
    obtain ⟨ls,v,src⟩ := copy_source a h hr hx ad ev
    exact (operand_places a h hr hx ad (o := .src) (by rw [Exec.operand?,Exec.acc?,src]; rfl) here).1 rfl

/-- Every output element has the stipulated origin. On initialized inputs in the numerical
scope, each lies within the error bound for its pair of rows. -/
theorem results :
    ∀ d, decodeKernelText text = .ok d → ∀ ℓ, Contract ℓ d → ℓ.Admits d →
      ∀ runs, (ℓ.prog d).Runs runs → (ℓ.prog d).Complete runs → ∀ (E : Type) (X : Exec _ E),
        (ℓ.prog d).Executes runs X → X.Admitted → Output ℓ d X ∧ (Settled ℓ d → Values ℓ d → Within ℓ d X) := by
  intro d hd ℓ h ha runs hr hc E X hx ad
  obtain rfl := Except.ok.inj (text.decoded.symm.trans hd)
  obtain ⟨nm,inj,total,named,_⟩ := id hx
  have origin := fun {i j} (hi : i < M ℓ) (hj : j < N ℓ) => Elements.origin ha h hr hx ad hc hi hj
  refine ⟨⟨?_,?_,fun _ _ => confined rfl h hr hx⟩,?_⟩
  · intro i hi j hj
    obtain ⟨_,_,_,_,_,_,_,o⟩ := origin hi hj
    exact o.element
  · intro w u dst shape wr iss
    obtain ⟨m,n,q,ch⟩ := sums_all ha h hr hx ad named inj total wr iss
    exact ⟨m,n,q,ch.summed⟩
  intro settled v i hi j hj fits
  obtain ⟨_,safe⟩ := (GemmFp4.safe ha h).1
  have valid : ¬X.Invalid := fun bad =>
    (safe runs hr.issued E X hx ad).2.1 (.inr (.inr (.inr (.inl bad))))
  have tn := Cells.tenure ha h hr hx ad named inj total
  have c := computed h settled hx ad (widths ha h hr hx ad valid named inj tn)
  obtain ⟨s,f,a,w,u,x,y,o⟩ := origin hi hj
  obtain ⟨ls,here,ends⟩ := o.ends c
  refine ⟨ls,_,here,ends,close h v hi hj fits ?_⟩
  intro z hz
  rw [← o.accumulator c hz, ← o.factor_word c]
  exact o.scaled

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.widths
#print axioms Lachesis.GemmFp4.results
