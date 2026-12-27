import Kernels.SparseAttention.Mask

/-! # Agreement between the two warps

The two maxima see their inputs in opposite orders. Resolve even a
signed-zero tie, then compare the votes over **all** heads. This argument
does not use the size hypothesis on a particular head. A common centre
does not imply the same approximate rescaling factor. -/

namespace Lachesis.SparseAttention
open Front
open Lachesis.Float (f32 MaxInput)

set_option maxRecDepth 4096
local notation "v[" x "]" => value f32 x

variable {x y u v : Nat}

/-- Distinct exponents cannot give the same magnitude when the higher
significand has a leading one. -/
private theorem binade {r s : Nat} {L K : ℤ} (hr : r < 2^24) (hl : -126 ≤ L)
    (hs : -126 < K → 2^23 ≤ s)
    (he : (r:ℝ) * 2^(L-23) = (s:ℝ) * 2^(K-23)) : K ≤ L := by
  by_contra! h
  have h1 : (r:ℝ) < s*2 := by exact_mod_cast (by have := hs (by omega); omega : r < s*2)
  have h2 : (2:ℝ)*2^(L-23) ≤ 2^(K-23) := by
    rw [show (2:ℝ)*2^(L-23) = 2^(1+(L-23)) by rw [zpow_add₀ two_ne_zero,zpow_one]]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) s)
  rw [← mul_assoc, ← he] at h3
  exact not_lt_of_ge h3 (mul_lt_mul_of_pos_right h1 (by positivity))

private theorem tied {x y : Nat} (hx : MaxInput x) (hy : MaxInput y)
    (fx : (f32.ex false x).fin = true) (fy : (f32.ex false y).fin = true)
    (he : v[x] = v[y]) :
    x = y ∨ (x = 0 ∨ x = 0x80000000) ∧ (y = 0 ∨ y = 0x80000000) := by
  by_cases h : v[x] = 0
  · have hz : |v[x]| < 1/2^149 := by rw [h]; norm_num
    exact .inr ⟨Float.f32_zero_of_tiny hx.1 fx hz,
      Float.f32_zero_of_tiny hy.1 fy (by rw [he] at hz; exact hz)⟩
  obtain ⟨a,L,r,hl,hr,hn,hw,hv⟩ := Float.f32_finite_word hx.1 fx
  obtain ⟨b,K,s,hk,hs,hm,hw',hv'⟩ := Float.f32_finite_word hy.1 fy
  have mag := congrArg abs he
  unfold value at mag he h
  rw [hv,hv'] at mag he
  rw [hv] at h
  simp only [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _),
    abs_of_pos (show (0:ℝ) < 2^(L-23) by positivity), abs_of_pos (show (0:ℝ) < 2^(K-23) by positivity),
    show ∀ a : Bool, |(if a then -1 else 1 : ℝ)| = 1 by intro a; cases a <;> norm_num, one_mul] at mag
  obtain rfl := le_antisymm (binade hr hl hm mag) (binade hs hk hn mag.symm)
  have eq : r = s := by exact_mod_cast mul_right_cancel₀ (by positivity) mag
  subst s
  have : a = b := by
    cases a <;> cases b <;> first | rfl | exfalso; apply h; simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul] at he ⊢; linarith
  exact .inl (by rw [hw,hw',this])

private theorem commute (hx : MaxInput x) (hy : MaxInput y) :
    let a := f32.ex false x
    let b := f32.ex false y
    a.pick true false b = b.pick true false a := by
  dsimp only
  rcases hx.2 with fx|ex <;> rcases hy.2 with fy|ey
  · rcases lt_trichotomy v[x] v[y] with e|e|e
    · unfold value at e
      unfold Float.Ex.pick
      rw [Float.f32_cmp fx fy, Float.f32_cmp fy fx,
        compare_lt_iff_lt.mpr e, compare_gt_iff_gt.mpr e]
    · rcases tied hx hy fx fy e with rfl|⟨rfl|rfl, rfl|rfl⟩ <;> rfl
    · unfold value at e
      unfold Float.Ex.pick
      rw [Float.f32_cmp fx fy, Float.f32_cmp fy fx,
        compare_gt_iff_gt.mpr e, compare_lt_iff_lt.mpr e]
  · subst y
    cases e : f32.ex false x <;> rw [e] at fx <;> first | rfl | contradiction
  · subst x
    cases e : f32.ex false y <;> rw [e] at fy <;> first | rfl | contradiction
  · rw [ex,ey]

private theorem pick_some (hx : MaxInput x) (hy : MaxInput y) :
    ∃ p, f32.round .rn false false ((f32.ex false x).pick true false (f32.ex false y)) = some p := by
  have same : (f32.ex false x).pick true false (f32.ex false y) = f32.ex false x ∨
      (f32.ex false x).pick true false (f32.ex false y) = f32.ex false y := by
    unfold Float.Ex.pick
    split <;> cases (f32.ex false x).isNeg <;> simp <;> cases (f32.ex false x) <;> simp
  rcases same with e|e
  · rw [e]; exact ⟨_,hx.round⟩
  · rw [e]; exact ⟨_,hy.round⟩


theorem G.peers (h : G high [x,y] u) (g : G high [y,x] v)
    (hx : MaxInput x) (hy : MaxInput y) : u = v := by
  obtain ⟨p,hp⟩ := pick_some hx hy
  have hu : u = p := Float.f32_scalar h hp
  rw [commute hx hy] at hp
  exact hu.trans (Float.f32_scalar g hp).symm

private theorem scalar_unique {a : Float.Arith} (h : G a [x,y] u) (g : G a [x,y] v)
    (he : ∃ p, f32.round .rn false false (a.eval .rn ([x,y].map (f32.ex false))) = some p) :
    u = v := by
  obtain ⟨_,hp⟩ := he
  exact (Float.f32_scalar h hp).trans (Float.f32_scalar g hp).symm

theorem G.same_change (h : G .sub [x,y] u) (g : G .sub [x,y] v)
    (hx : MaxInput x) (hy : (f32.ex false y).fin = true) : u = v := by
  refine scalar_unique h g ?_
  simp only [List.map_cons,List.map_nil]
  obtain ⟨t,ht⟩ := Float.Fmt.decode_fin hy
  rw [show f32.ex false y = .num (f32.model y).signBit t.sig.natAbs 1 (t.exp - t.frac)
     by rw [Float.Fmt.ex,ht]; rfl]
  rcases hx.2 with fx|e
  · obtain ⟨s,hs⟩ := Float.Fmt.decode_fin fx
    rw [show f32.ex false x = .num (f32.model x).signBit s.sig.natAbs 1 (s.exp - s.frac)
      by rw [Float.Fmt.ex,hs]; rfl]
    suffices ∀ b n d k, ∃ p, f32.round .rn false false (.num b n d k) = some p by exact this _ _ _ _
    intro b n d k
    rw [Float.Fmt.round]
    generalize (if n = 0 then 0 else f32.mag .rn b false n d k) = mag
    dsimp only
    by_cases h : mag ≤ f32.maxFin
    · rw [ite_eq_left h]; exact ⟨_,rfl⟩
    · rw [ite_eq_right h]; cases b <;> exact ⟨_,rfl⟩
  · subst x; exact ⟨negInf,rfl⟩

variable {k : KLaunch} {d : KDecoded} {w : Row} {r g t b h : Nat}

namespace Ordinary
variable (a : Ordinary k d r g) (c : Computes k d r g false w)
include a c

theorem both_input (ht : t < tiles k r) (hb : b < 2) (hh : h < 32) :
    MaxInput (w.lane t b h).both :=
  ((c.1 t ht b hb h hh).2.2.1.maximum (a.peak c ht hb hh) (a.peak c ht (by omega) hh)).1

theorem both_eq (ht : t < tiles k r) (hh : h < 32) :
    (w.lane t 0 h).both = (w.lane t 1 h).both :=
  (c.1 t ht 0 (by decide) h hh).2.2.1.peers (c.1 t ht 1 (by decide) h hh).2.2.1
    (a.peak c ht (by decide) hh) (a.peak c ht (by decide) hh)

theorem centers (ht : t < tiles k r) : ∀ h < 32, (w.lane t 0 h).center = (w.lane t 1 h).center := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    let old := fun b h => if t = 0 then 0xf149f2ca else (w.lane (t-1) b h).center
    have hold (h : Nat) (hh : h < 32) : old 0 h = old 1 h ∧
        old 0 h < 2^32 ∧ (f32.ex false (old 0 h)).fin = true := by
      unfold old
      split
      · exact ⟨rfl,by decide,rfl⟩
      · exact ⟨ih _ (by omega) (by omega) h hh,a.center c (by omega) (by decide : 0 < 2) hh⟩
    have move : w.moves t 0 = w.moves t 1 := by
      unfold Row.moves
      apply Bool.eq_iff_iff.mpr
      rw [List.any_eq_true,List.any_eq_true]
      refine exists_congr fun h => and_congr_right fun hh => ?_
      rw [List.mem_range] at hh
      have hu := (c.1 t ht 0 (by decide) h hh).2.2.2.2.1
      have hv : G .sub [(w.lane t 1 h).both,old 1 h] (w.lane t 1 h).change :=
        (c.1 t ht 1 (by decide) h hh).2.2.2.2.1
      rw [← a.both_eq c ht hh, ← (hold h hh).1] at hv
      rw [hu.same_change hv (a.both_input c ht (by decide) hh) (hold h hh).2.2]
    intro h hh
    have u := (c.1 t ht 0 (by decide) h hh).2.2.2.2.2.1
    have v := (c.1 t ht 1 (by decide) h hh).2.2.2.2.2.1
    have ho := (hold h hh).1
    unfold old at ho
    rw [← a.both_eq c ht hh,← move,← ho] at v
    split at u <;> rename_i hm
    · rw [ite_eq_left hm] at v
      have hx := a.both_input c ht (by decide : 0 < 2) hh
      have hy : MaxInput (old 0 h) := ⟨(hold h hh).2.1,.inl (hold h hh).2.2⟩
      exact scalar_unique u.1 v.1 (pick_some hx hy)
    · rw [ite_eq_right hm] at v
      exact u.1.trans v.1.symm

end Ordinary
end Lachesis.SparseAttention
