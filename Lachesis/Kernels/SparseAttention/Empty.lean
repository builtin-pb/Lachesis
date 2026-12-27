import Kernels.SparseAttention.Mask

/-! # The two empty-row sentinels

A running top of −∞ makes both contributions to the denominator zero.
The vote is over a single half. Even the other half's unused data
cannot make any of these warps take the nonempty branch. -/

namespace Lachesis.SparseAttention
open Front

private theorem log_empty {l : Nat} (h : LogWord 0 l) : l = negInf := by
  obtain ⟨x,hx,hl⟩ := h
  change G .mul [0,0x4b000000] x at hx
  obtain rfl := Float.f32_scalar hx (p := 0) rfl
  exact hl

namespace Ordinary
variable {k : KLaunch} {d : KDecoded} {r g t b h e : Nat} {w : Row}
variable (a : Ordinary k d r g) (c : Computes k d r g false w) (empty : kept k r = ∅)
include a c empty

theorem empty_top (ht : t < tiles k r) (hb : b < 2) (hh : h < 32) :
    (w.lane t b h).top = negInf := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    have peak : ∀ b < 2, (w.lane t b h).peak = negInf := by
      intro j hj
      refine (c.1 t ht j hj h hh).2.1.empty (fun i hi => a.masked c ht hj hh hi ?_) a.1
      exact Bool.eq_false_iff.mpr fun hsel => by
        have := kept_iff.mpr hsel
        simp [empty] at this
    have u := c.1 t ht b hb h hh
    have hm := u.2.2.1
    rw [peak b hb,peak (1-b) (by omega)] at hm
    have m := Float.f32_scalar hm (p := negInf) rfl
    have ho : (if t = 0 then negInf else (w.lane (t-1) b h).top) = negInf := by
      split
      · rfl
      · exact ih _ (by omega) (by omega)
    have hp := u.2.2.2.1
    rw [m, ho] at hp
    exact Float.f32_scalar hp rfl

/-- All 32 heads abstain. The machine still issues a division with
a NaN operand, but the branch discards the result. -/
theorem empty_denominator (hb : b < 2) (hh : h < 32) : w.denominator b h = 0 := by
  have ht : tiles k r - 1 < tiles k r := by have := two_le_tiles k r; omega
  have u := (c.2.2 b hb h hh).1
  simp only [Lane.sum, a.empty_top c empty ht hb hh,
    a.empty_top c empty ht (by omega : 1-b < 2) hh, ↓reduceIte] at u
  exact Float.f32_scalar u rfl

theorem empty_result (hh : h < 32) (he : e < 512) :
    w.out h e = 0 ∧ w.lse h = posInf := by
  have ht : tiles k r - 1 < tiles k r := by have := two_le_tiles k r; omega
  constructor
  · let b := e/128%2
    have hb : b < 2 := Nat.mod_lt _ (by decide)
    have hm : w.live b = false := by
      apply Bool.eq_false_iff.mpr
      intro hu
      obtain ⟨i,hi,hi'⟩ := List.any_eq_true.mp hu
      rw [a.empty_denominator c empty hb (List.mem_range.mp hi)] at hi'
      contradiction
    have f := c.2.2 b hb h hh
    have hr := f.2.1
    rw [ite_eq_right (by simp [hm])] at hr
    obtain ⟨x,hx,hy⟩ := f.2.2.1 e he rfl
    rw [hr, ite_eq_right (by simp [hm])] at hx
    obtain rfl := Float.f32_scalar hx (p := 0) rfl
    exact hy.zero
  · obtain ⟨l,z,hl,hz,hz'⟩ := (c.2.2 0 (by decide) h hh).2.2.2 rfl
    rw [a.empty_denominator c empty (by decide : 0 < 2) hh] at hl
    simp only [Lane.shift, a.empty_top c empty ht (by decide : 0 < 2) hh,
      log_empty hl, ↓reduceIte] at hz
    exact hz'.trans (ite_eq_left (Float.f32_scalar hz rfl))

end Ordinary
end Lachesis.SparseAttention

#print axioms Lachesis.SparseAttention.Ordinary.logical
#print axioms Lachesis.SparseAttention.Ordinary.empty_result
