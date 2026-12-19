import Proofs.FA4.Invariance.Sites

/-!
# Operands and results at exponential sites

The saved registers identify the maximum and correction factor.
For a hardware exponential pair, the two words are the actual inputs
of the conversion. The polynomial expansion is compared separately.
-/

namespace Lachesis.FA4.Out.Exact

open Lachesis.Flow Lachesis.Front
open Lachesis.Flow.Origin (Refines result)
open Softmax

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {t : Thread ℓ} {x : ThreadTape d runs t} {φ : Nat → List Nat → Nat}
  {i k old m a n l h : Nat} {S : Nat → Nat} {p : Bool}

def factorPC (d : KDecoded) : Nat :=
  let cs := code d false
  first false + exponential cs false (result cs (Graph.delta (layout false)))

def expPC (d : KDecoded) (p : Bool) (k j : Nat) : Nat :=
  let cs := code d p
  first p + exponential cs p (Graph.half cs k j)

theorem decision (hd : decodeKernelText text = .ok d) (fixed : FixedApprox φ x)
    (seg : Origin.Segment x i (code d false))
    (pc : ∀ k < (code d false).length, (x.st (i+k)).pc = first false+k)
    (src : Sources (layout false) x i S)
    (reg : Register (layout false) x i (code d false) false old m a n) :
    ∃ peak diff delta, Peak false old S peak ∧
      (single .sub).gives [old,sanitize AluOp.apply id peak] diff ∧
      (single .mul).gives [arg ℓ 9 0 4,diff] delta ∧
      m = Softmax.select delta old peak ∧
      a = Softmax.select delta 0x3f800000 (φ (factorPC d) [delta]) := by
  have hv := Graph.checked hd false
  simp only [Graph.valid,Graph.center,Graph.repeated,Bool.and_eq_true,
    Bool.false_eq_true,↓reduceIte,beq_iff_eq] at hv
  obtain ⟨⟨⟨⟨hp,⟨⟨⟨hdiff,hm⟩,hf⟩,-⟩⟩,hr⟩,-⟩,-⟩ := hv
  obtain ⟨peak,hp',hg⟩ := seg.result hp
  have hpv : Refines x i (result (code d false) (layout false).peak) {peak} :=
    fun _ h => (hp' _).mp h
  obtain ⟨prev,v,delta,hprev,hsub,hprod,hdv⟩ := src.delta seg hpv hdiff
  cases Option.some.inj ((reg.prev rfl).symm.trans hprev)
  obtain ⟨z,hz,hsel⟩ := seg.result hm
  refine ⟨peak,v,delta,src.peak (fun _ => reg.prev rfl) hg,hsub,hprod,?_,?_⟩
  · rw [Option.some.inj (reg.max.symm.trans (Softmax.snapshot hr hz))]
    exact Softmax.selected (spec:=layout false) (.reg (reg.prev rfl)) hpv hdv hsel
  · have chk := (sites hd false).1
    simp only [control,Bool.and_eq_true] at chk
    have hx := (observe fixed seg pc chk.1 hdv).1
    obtain ⟨_,hy,h⟩ := seg.result chk.2
    rw [Option.some.inj ((reg.mul rfl).symm.trans (Softmax.snapshot hf hy))]
    exact Softmax.selected (spec:=layout false) (.imm _) hx hdv h

theorem hardware_pair (hd : decodeKernelText text = .ok d) (fixed : FixedApprox φ x)
    (seg : Origin.Segment x i (code d p))
    (pc : ∀ k < (code d p).length, (x.st (i+k)).pc = first p+k)
    (src : Sources (layout p) x i S)
    (bias : Refines x i (result (code d p) (layout p).offset) {n})
    (hk : k < 64) (he : emulated k = false)
    (hcv : Consumed casts x i (code d p) k l h) :
    ∃ v, (packed .fma).gives [cat 32 (S (2*k+1)) (S (2*k)),dup (arg ℓ 9 0 4),dup n] v ∧
      l = φ (expPC d p k 0) [element v 0] ∧ h = φ (expPC d p k 1) [element v 1] := by
  have hv := Graph.checked hd p
  simp only [Graph.valid,Bool.and_eq_true,List.all_eq_true,List.mem_range] at hv
  obtain ⟨v,hF,hv⟩ := src.fma_word hk seg (hv.2 k hk) bias
  have check := (sites hd p).2 k hk he
  simp only [operands,Bool.and_eq_true] at check
  have hl := (observe fixed seg pc check.1.1 (hv.part (32*0) 32)).1
  have hh := (observe fixed seg pc check.1.2 (hv.part (32*1) 32)).1
  obtain ⟨as,r,ns,_,hc,hns,hargs,-⟩ := seg.operands check.2
  obtain ⟨as',r',_,hc',hns',-⟩ := hcv
  cases hc.symm.trans hc'
  cases hns.symm.trans hns'
  exact ⟨v,hF,hl (List.forall₂_cons.mp (List.forall₂_cons.mp hargs).2).1,
    hh (List.forall₂_cons.mp hargs).1⟩

theorem soft_pc {f : Profile ℓ runs} {c : Nat} {b : Matrix.Block ℓ c}
    {inspect : Cut.Inspection} {rows : List Cut.Row}
    (v : Visit b f x i) (hp : Cut.Page inspect f x rows) :
    ∀ k < (code d (b.z == 0)).length, (x.st (i+k)).pc = first (b.z == 0)+k := by
  intro k hk
  have le : k ≤ width (b.z == 0) := by simp only [Softmax.code,List.length_take] at hk; omega
  rw [location hp (by have := v.before; omega),v.atPos k le]
  rfl

#print axioms decision
#print axioms hardware_pair

end Lachesis.FA4.Out.Exact
