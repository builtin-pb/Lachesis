import Kernels.GemmFp4.Unit
import Kernels.GemmFp4.BoundComputed

/-! # The accumulation from what each unit read and wrote

The output statement forgets the order of the reads within a unit. We keep that order here
to apply the model's `Mma.outs` to the very same reads that witness the input provenance. -/

namespace Lachesis.GemmFp4
open Front Numeric

variable (ℓ : KLaunch) (d : KDecoded) {E : Type} (X : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E)

/-- The accesses of each issued multiply, in operand order. -/
def Chain (m n : Nat) : Nat → E → Prop
  | 0, _ => False
  | q + 1, w => X.Writes w ∧ (X.fp w).length = 128 * 256 ∧ (∃ u dst shape, X.Issued w u (.mma dst shape)) ∧
    ∃ (a : E) (b : Nat → E) (sa sb : E) (prev : Option E),
    (X.SameUnit a w ∧ X.operand? a = some .src ∧ (X.fp a).length = 128 * 32 ∧
      ∀ i < 128, ∀ c < 32, Supplied X a (32 * i + c) (two ℓ (tensor ℓ d 2) (M ℓ) (128 * m + i) (32 * q + c))) ∧
    (∀ h < 2, X.SameUnit (b h) w ∧ X.operand? (b h) = some .src ∧ (X.fp (b h)).length = 128 * 32 ∧ X.ctaOf (b h) % 2 = h ∧
      ∀ j < 128, ∀ c < 32,
        Supplied X (b h) (32 * j + c) (two ℓ (tensor ℓ d 4) (N ℓ) (256 * n + 128 * h + j) (32 * q + c))) ∧
    (X.SameUnit sa w ∧ X.operand? sa = some .tmem ∧ (X.fp sa).length = 128 ∧
      ∀ i < 128, Filled X sa i fun t => scale ℓ (tensor ℓ d 6) (M ℓ) (128 * m + i) (4 * q + t)) ∧
    (X.SameUnit sb w ∧ X.operand? sb = some .tmem ∧ (X.fp sb).length = 4 * 256 ∧
      ∀ p < 4, ∀ j < 256, Filled X sb (256 * p + j) fun t => scale ℓ (tensor ℓ d 8) (N ℓ) (256 * n + j) (4 * q + t)) ∧
    Packed (X.rv a) (X.rv (b 0)) (X.rv (b 1)) (X.rv sa) (X.rv sb) (Option.map X.rv prev) (X.wv w) ∧
    if q = 0 then prev = none ∧ ∀ c, X.SameUnit c w → X.operand? c ≠ some .acc
    else ∃ c v, prev = some c ∧ X.SameUnit c w ∧ X.operand? c = some .acc ∧ Chain m n q v ∧ X.fp c = X.fp w ∧ X.fp v = X.fp w ∧
      ∀ l, X.In c l → X.rf v l c

variable {ℓ d X} {m n q i j : Nat} {w : E}

theorem Chain.summed (ch : Chain ℓ d X m n q w) : Summed ℓ d X m n q w := by
  induction q generalizing w with
  | zero => exact ch
  | succ q ih =>
    rw [Chain] at ch
    obtain ⟨wr,len,iss,a,b,sa,sb,prev,A,B,S,T,_,p⟩ := ch
    rw [Summed]
    refine ⟨wr,len,iss,⟨a,A⟩,fun h hh => ⟨b h,B h hh⟩,⟨sa,S⟩,⟨sb,T⟩,?_⟩
    by_cases h : q = 0 <;> simp only [h, ite_true, ite_false] at p ⊢
    · exact p.2
    obtain ⟨c,v,_,u,o,r,rest⟩ := p
    exact ⟨c,v,u,o,ih r,rest⟩

/-- One number in the packed write, read back at the same position. -/
theorem read_cell {r : E} {l : Loc} {z p k : Nat} (ad : X.Admitted)
    (num : (X.rv r).obj = false) (wide : (X.space l).bits = 32)
    (read : (X.fp r)[p]? = some l) (at_ : (X.fp w)[k]? = some l)
    (rf : X.rf w l r) (part : (X.wv w).part 32 k = some z) : (X.rv r).part 32 p = some z := by
  rcases ad.wf.rv_wf r (ad.wf.rf_wf _ _ _ rf).2.1 with ⟨bad,-⟩ | ⟨-,parts⟩
  · rw [num] at bad; cases bad
  have := (parts w l rf).2 p k z read at_ (by rw [wide]; exact part)
  rwa [wide] at this

/-- The packed write contains the fold of the exact inputs through the measured path. -/
theorem Chain.cell (C : Computed ℓ d X) (ch : Chain ℓ d X m n q w) (hi : i < 128) (hj : j < 256)
    {z : Nat} (total : sum ℓ d (128*m+i) (256*n+j) q = some z) :
    (X.wv w).part 32 (256*i+j) = some z := by
  induction q generalizing w z with
  | zero => exact False.elim ch
  | succ q ih =>
    rw [Chain] at ch
    obtain ⟨_,len,_,a,b,sa,sb,prev,A,B,S,T,unit',p⟩ := ch
    unfold sum at total
    rw [List.range_succ (n := q),List.foldlM_append] at total
    obtain ⟨x,prior,dot⟩ := Option.bind_eq_some_iff.mp total
    have acc : (prev.map X.rv).elim (some 0) (·.part 32 (256*i+j)) = some x := by
      split at p
      · rename_i e
        rw [p.1]; subst q
        exact prior
      obtain ⟨c,v,rfl,_,op,chain,fp,fv,rf⟩ := p
      have hw := C.cells c (.inr op)
      have bound : 256*i+j < (X.fp w).length := by omega
      have at_ := List.getElem?_eq_getElem bound
      let l := (X.fp w)[256*i+j]
      have mem : X.In c l := by rw [Exec.In,fp]; exact List.mem_of_getElem? at_
      exact read_cell C.admitted hw.1 (hw.2 l mem) (by rw [fp]; exact at_) (by rw [fv]; exact at_) (rf l mem) (ih chain prior)
    have rowA := C.row_digits A.2.1 (C.numbers _ List.mem_cons_self) (A.2.2.2 i hi)
    have half : j/128 < 2 := by omega
    have R := B (j/128) half
    have rowB := C.row_digits R.2.1 (C.numbers _ (List.mem_cons_of_mem _ List.mem_cons_self)) (R.2.2.2.2 (j%128) (by omega))
    rw [show 256*n+128*(j/128)+j%128 = 256*n+j by omega] at rowB
    have side : X.rv (b (j/128)) = if j/128 = 0 then X.rv (b 0) else X.rv (b 1) := by
      split
      · next e => rw [e]
      · rw [show j/128 = 1 by omega]
    rw [side] at rowB
    have s := C.cells sa (.inl S.2.1)
    have t := C.cells sb (.inl T.2.1)
    obtain ⟨u,hu,us⟩ := C.cell_codes s.1 s.2 (fun _ => C.factors _ List.mem_cons_self _ _) (S.2.2.2 i hi)
    obtain ⟨v,hv,vs⟩ := C.cell_codes t.1 t.2 (fun _ => C.factors _ (List.mem_cons_of_mem _ List.mem_cons_self) _ _) (T.2.2.2 (i/32) (by omega) j hj)
    apply unit'.cell hi hj (A := fun κ => seqA ℓ d (128*m+i) (64*q+κ)) (B := fun κ => seqB ℓ d (256*n+j) (64*q+κ)) rowA rowB hu hv acc
    rw [List.map_congr_left (fun k hk => us k (List.mem_range.mp hk)),List.map_congr_left (fun k hk => vs k (List.mem_range.mp hk))]
    simpa using dot

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.Chain.cell
