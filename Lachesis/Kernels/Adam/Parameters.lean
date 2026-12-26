import Kernels.Adam.Decode
import Kernels.Adam.Ownership

/-! # Scalar arguments and the CTA's indirect metadata loads -/

namespace Lachesis.Adam

open Front Flow

variable {ℓ : KLaunch} {d : KDecoded} {t : Fin ℓ.nctas × Fin ℓ.nthreads}

/-- Look up the declaration in the decoded parameter layout. -/
theorem Parameters.load (hd : Parameters d)
    {i p s al o k : Nat} {a : Term} {v : Value}
    (hl : layout[i]? = some (p, s, al)) (hk : 0 < k) (hal : al % k = 0) (ho : o % k = 0)
    (hend : o + k ≤ s) (ha : a.eval (values ℓ t 0) = p + o)
    (hf : Fits (values ℓ t 0) v ((ℓ.arg i).field o k)) :
    Transfer.Ok (ℓ.env d t.1 t.2) (values ℓ t 0) (Inputs ℓ d) (Private d (Own ℓ t)) (.load (.sp .param) k a v) := by
  rw [← hd.1, List.getElem?_map] at hl
  obtain ⟨q,hq,he⟩ := Option.map_eq_some_iff.mp hl
  obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj he |>.imp_right Prod.mk.inj
  exact Inputs.load hq (hd.2.2.1 _ (List.mem_of_getElem? hq)) hk hal ho hend ha hf

theorem params_ok (hc : Setup ℓ d) (hd : Parameters d) :
    ∀ a ∈ params (ℓ.arg 10), a.Ok (ℓ.env d t.1 t.2) (values ℓ t 0) (Inputs ℓ d) (Private d (Own ℓ t)) := by
  have hb := (hc.cta t.1).trans_le hc.grid.2
  have hs := (hc.work _ (hc.cta t.1)).1
  have hblock : blockRow.eval (values ℓ t 0) = 786432 + t.1.val := by
    change (786432 + t.1.val % 2^32 % 2^64) % 2^64 = _
    omega
  have hchunk : chunkRow.eval (values ℓ t 0) = 786432 + 4 * t.1.val := by
    change AluOp.apply (.add 64)
      [blockRow.eval (values ℓ t 0), AluOp.apply (.mulWide 32 false) [t.1.val, 3]] = _
    rw [hblock, mulWide32 false (by omega) (by decide +kernel), AluOp.apply]
    omega
  have hrow : tensorRow.eval (values ℓ t 0) = 786432 + 8 * slot ℓ t.1 := by
    change AluOp.apply (.add 64)
      [786432, AluOp.apply (.mulWide 32 false) [slot ℓ t.1, 8]] = _
    rw [mulWide32 false (by omega) (by decide +kernel), AluOp.apply]
    omega
  have floats (i : Nat) (h : 4 ≤ i ∧ i < 12) :
      (scalar i (fpArg i)).Ok (ℓ.env d t.1 t.2) (values ℓ t 0) (Inputs ℓ d) (Private d (Own ℓ t)) :=
    hd.load (i := i) (o := 0)
      ((show ∀ j < 12, 4 ≤ j → layout[j]? = some (262144*(j+1),4,4) by decide +kernel) i h.2 h.1)
      (by decide +kernel) rfl rfl (by decide +kernel) rfl (fits_term.mpr (by
        have he : ¬ i < 4 := by omega
        simp [Term.eval, values, he]))
  have field (o : Nat) {k : Nat} {a : Term} {v : Value} :=
    hd.load (t := t) (o := o) (k := k) (a := a) (v := v)
      (i := 2) (p := 786432) (s := 3048) (al := 8) rfl
  have ptrs (j : Nat) (hj : j < 4) :
      (pointer j).Ok (ℓ.env d t.1 t.2) (values ℓ t 0) (Inputs ℓ d) (Private d (Own ℓ t)) := by
    refine field (288*j + 8*slot ℓ t.1)
      (by decide +kernel) rfl (by omega) (by omega) ?_ (fits_term.mpr (by simp [Term.eval, values, hj, ptr]))
    rw [Term.eval, hrow, ofInt]
    omega
  simp only [params, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨?_, floats 6 (by decide +kernel), floats 7 (by decide +kernel), floats 8 (by decide +kernel),
    floats 9 (by decide +kernel), ?_, ?_, ?_, ?_, ptrs 0 (by decide +kernel), ptrs 1 (by decide +kernel),
    ptrs 2 (by decide +kernel), ptrs 3 (by decide +kernel), floats 11 (by decide +kernel),
    floats 5 (by decide +kernel), floats 4 (by decide +kernel)⟩
  · refine hd.load (i := 0) (p := 262144) (s := 8) (al := 8) (o := 0)
      rfl (by decide +kernel) rfl rfl (by decide +kernel) rfl (fits_term.mpr ?_)
    have := hc.chunkSize
    rw [Term.eval, values, Nat.field, pow_zero, Nat.div_one]
    omega
  · refine hd.load (i := 10) (p := 2883584) (s := 4) (al := 4) (o := 0)
      rfl (by decide +kernel) rfl rfl (by decide +kernel) rfl (fits_term.mpr ?_)
    have := hc.mode
    rw [Term.eval, Nat.field, pow_zero, Nat.div_one]
    omega
  · refine field (1440 + t.1.val)
      (by decide +kernel) rfl (Nat.mod_one _) (by omega) ?_ (fits_term.mpr rfl)
    rw [Term.eval, hblock, ofInt]
    omega
  · refine field (1760 + 4*t.1.val)
      (by decide +kernel) rfl (by omega) (by omega) ?_ (fits_term.mpr rfl)
    rw [Term.eval, hchunk, ofInt]
    omega
  · refine field (1152 + 8*slot ℓ t.1)
      (by decide +kernel) rfl (by omega) (by omega) ?_ (fits_term.mpr ?_)
    · rw [Term.eval, hrow, ofInt]
      omega
    · have hn := hc.small _ (hc.used t.1)
      change numel ℓ (slot ℓ t.1) = _
      unfold numel Nat.field at hn ⊢
      omega

end Lachesis.Adam
