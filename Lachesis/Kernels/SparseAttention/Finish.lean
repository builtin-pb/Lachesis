import Kernels.SparseAttention.LogEnd
import Kernels.SparseAttention.Normalize

/-! # The two stores on a nonempty row

The column owner normalizes with its own denominator. Warp zero writes the
logarithm. The centers and denominators need not coincide between warps. -/

namespace Lachesis.SparseAttention
open Front
open Lachesis.Float (f32 bf16)

set_option maxRecDepth 4096
local notation "v[" x "]" => value f32 x

/-- Adding +0 is subtracting −0. The exact difference is representable. -/
private theorem unchanged {u f : Nat} (h : G .add [u,0] f) (hw : u < 2^32)
    (fu : (f32.ex false u).fin = true) (hl : 1/2 ≤ v[u]) (hu : v[u] ≤ 2^20) :
    (f32.ex false f).fin = true ∧ v[f] = v[u] := by
  have hs : (AluOp.flt .sub f32 1 .rn false false).gives [u,0x80000000] f = true := h
  have hz : ((f32.ex false 0x80000000).toRat : ℝ) = 0 := by
    norm_num [show f32.ex false 0x80000000 = .num true 0 1 (-149) from rfl, Float.Ex.toRat]
  obtain ⟨s,L,k,hL,hk,-,-,hv⟩ := Float.f32_finite_word hw fu
  have he : |((f32.ex false u).toRat : ℝ) - ((f32.ex false 0x80000000).toRat : ℝ)| =
      (k:ℝ)*2^(L-23) := by
    rw [hz, sub_zero, hv, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k),
      abs_of_pos (by positivity : (0:ℝ) < 2^(L-23))]
    cases s <;> simp
  have hb : (k:ℝ)*2^(L-23) ≤ 2^127 := by
    rw [← he, hz, sub_zero]
    change |v[u]| ≤ _
    rw [abs_of_nonneg (by linarith only [hl])]
    exact hu.trans (by norm_num)
  have hr := Float.f32_sub_exact hs fu rfl hk hL he hb
  rw [hz, sub_zero] at hr
  exact hr

variable {k : KLaunch} {d : KDecoded} {r g h e b : Nat} {w : Row}

private theorem reciprocal (hfin : Finish k r w b h) (hh : h < 32)
    (fc : (f32.ex false (w.lane (tiles k r - 1) b h).shift).fin = true)
    (fu : (f32.ex false (w.denominator b h)).fin = true)
    (hl : 1/2 ≤ v[w.denominator b h]) (hu : v[w.denominator b h] ≤ 2^20) :
    w.live b = true ∧ ∃ f, (f32.ex false f).fin = true ∧ v[f] = v[w.denominator b h] ∧
      Float.Holds (.div false) false [one,f] (w.reciprocal b h) := by
  have live : w.live b = true := by
    refine List.any_eq_true.mpr ⟨h, List.mem_range.mpr hh, ?_⟩
    have gt : v[0] < v[w.denominator b h] := by
      rw [show v[0] = 0 from Float.f32_zero]; linarith only [hl]
    unfold value at gt
    unfold cmp
    rw [Float.f32_cmp fu (y := 0) rfl, compare_gt_iff_gt.mpr gt]
    rfl
  have hr := hfin.2.1
  rw [ite_eq_left live] at hr
  obtain ⟨y,a,f,hy,ha,hf,hr⟩ := hr
  have ey : y = negInf := by
    apply Float.f32_scalar hy
    simp only [List.map_cons, List.map_nil, show f32.ex false negInf = .inf true from rfl]
    cases he : f32.ex false (w.lane (tiles k r - 1) b h).shift <;>
      rw [he] at fc <;> first | contradiction | rfl
  rw [ey] at ha
  rw [Float.Holds.ex2_masked' ha] at hf
  obtain ⟨ff,ef⟩ := unchanged hf (AluOp.gives_f32_lt hfin.1) fu hl hu
  exact ⟨live, f, ff, ef, hr⟩

private theorem mean_bounds {a m : ℝ} (hne : kept k r ≠ ∅)
    (hv : ∀ i ∈ kept k r, |value bf16 (cache k d (slot k r i) e)| ≤ m) :
    0 < mass k d r a h ∧ |mean k d r a h e id| ≤ mean k d r a h e abs ∧
    mean k d r a h e abs ≤ m := by
  have hw (i) : 0 < weight k d r a h i := Real.exp_pos _
  have hp : 0 < mass k d r a h := Finset.sum_pos (fun i _ => hw i)
    (Finset.ne_empty_iff_nonempty.mp hne)
  refine ⟨hp, ?_, ?_⟩
  · unfold mean
    rw [abs_div, abs_of_pos hp]
    refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans_eq ?_) hp.le
    exact Finset.sum_congr rfl fun i _ => by rw [abs_mul, abs_of_pos (hw i), id_eq]
  · unfold mean
    rw [div_le_iff₀ hp, mul_comm m, mass, Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hv i hi) (hw i).le

/-- The conclusion of Close at one supplied scale, score bound and
value bound. All errors above the division use the same translated mass. -/
theorem Computes.finish {logical : Bool} {a T m : ℝ}
    (c : Computes k d r g logical w) (hh : h < 32) (he : e < 512)
    (hne : kept k r ≠ ∅) (hs : Size k d r (32*g+h) T)
    (hm : 1/2^100 ≤ m) (hv : ∀ i ∈ kept k r, |value bf16 (cache k d (slot k r i) e)| ≤ m)
    (hd : ∀ b < 2,
      let x := w.lane (tiles k r - 1) b h
      let u := w.denominator b h
      let Z := mass k d r a (32*g+h) * Real.exp (-(v[x.center] * Real.log 2))
      x.top ≠ negInf ∧ (f32.ex false x.center).fin = true ∧ |v[x.center]| ≤ 1026 ∧
      1/2 ≤ Z ∧ (f32.ex false u).fin = true ∧ 1/2 ≤ v[u] ∧ v[u] ≤ 2^20 ∧
      |v[u]-Z| ≤ (T/40000 + 1/8192)*Z)
    (hn : let t := tiles k r - 1
          let x := w.lane t (e/128%2) h
          let Z := mass k d r a (32*g+h) * Real.exp (-(v[x.center] * Real.log 2))
          let p := w.acc t h e
          (f32.ex false p).fin = true ∧ |v[p]| ≤ 2^40 ∧
          |v[p]-mean k d r a (32*g+h) e id*Z| ≤
            ((0.0043 + T/39000)*mean k d r a (32*g+h) e abs + m/2^12)*Z) :
    (bf16.ex false (w.out h e)).fin = true ∧ (f32.ex false (w.lse h)).fin = true ∧
    |v[w.lse h] - Real.log (mass k d r a (32*g+h))| ≤ 1/2^11 + T/2^15 ∧
    |value bf16 (w.out h e) - mean k d r a (32*g+h) e id| ≤
      (9/2^10 + T/2^14)*mean k d r a (32*g+h) e abs + m/2^11 := by
  obtain ⟨hp, hM, hA⟩ := mean_bounds (h := 32*g+h) (a := a) hne hv
  have log : (f32.ex false (w.lse h)).fin = true ∧
      |v[w.lse h] - Real.log (mass k d r a (32*g+h))| ≤ 1/2^11 + T/2^15 := by
    have f := c.2.2 0 (by decide) h hh
    obtain ⟨l,z,hl,hfma,hy⟩ := f.2.2.2 rfl
    obtain ⟨ht, fc, sc, -, fu, lo, hi, hu⟩ := hd 0 (by decide)
    rw [Lane.shift, ite_eq_right ht] at hfma
    exact LogWord.finish hl hfma hy (AluOp.gives_f32_lt f.1) fu lo hi fc sc hp hs.1 hs.2.1 hu
  have hb : e/128%2 < 2 := Nat.mod_lt _ (by decide)
  have f := c.2.2 _ hb h hh
  obtain ⟨ht, fc, -, hz, fu, lo, hi, hu⟩ := hd _ hb
  obtain ⟨live, v, fv, ev, hr⟩ := reciprocal f hh
    (by rw [Lane.shift, ite_eq_right ht]; exact fc) fu lo hi
  obtain ⟨y,hy,ho⟩ := f.2.2.1 e he rfl
  rw [ite_eq_left live] at hy
  rw [← ev] at lo hi hu
  obtain ⟨fo, eo⟩ := normalize hs.1 hs.2.1 hz ((abs_nonneg _).trans hM) hM hm hA
    fv lo hi hu hn.1 hn.2.1 hn.2.2 hr hy ho
  exact ⟨fo, log.1, log.2, eo⟩

end Lachesis.SparseAttention

#print axioms Lachesis.SparseAttention.Computes.finish
