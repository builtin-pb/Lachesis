import Proofs.Kit.Value.Round.Convert

/-!
# Error propagation through a positive floating-point sum

The relative error depends on the depth d, the subnormal floor on
the total number of nodes n. The input may also be a single rounded
product. Bounds for trees of up to 2¹⁶ nodes keep every intermediate
finite when the input magnitudes are at most 2⁶⁴.
-/

namespace Lachesis.Float

local notation "v[" x "]" => (Ex.toRat (Fmt.ex f32 false x) : ℝ)

set_option maxRecDepth 2048

structure SumEstimate (d n : Nat) (x : ℝ) (w : Nat) : Prop where
  positive : 0 ≤ x
  bound : x ≤ n*2^64
  finite : (f32.ex false w).fin = true
  nonneg : 0 ≤ v[w]
  zero : x = 0 → v[w] = 0
  error : |v[w]-x| ≤ (1.01*d/2^24)*x + n/2^149

theorem f32_nearest_zero {a : Nat} (hf : (f32.ex false a).fin = true)
    {x : ℝ} (he : |v[a]-x| ≤ max (|x|/2^24) (1/2^150)) (hz : x = 0) : v[a] = 0 := by
  rw [hz,sub_zero,abs_zero] at he
  apply (Fmt.gap hf).resolve_right
  exact not_le.mpr (he.trans_lt (by change max ((0:ℝ)/2^24) (1/2^150) < 2^(-149:ℤ); norm_num))

namespace SumEstimate

variable {a b c d n m : Nat} {x y : ℝ}

theorem input (hf : (f32.ex false a).fin = true) (hl : 0 ≤ v[a]) (hu : v[a] ≤ 2^64)
    (hn : 1 ≤ n) : SumEstimate d n v[a] a := by
  refine ⟨hl,hu.trans (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hn)),hf,hl,id,?_⟩
  rw [sub_self,abs_zero]
  positivity

theorem product (hg : (AluOp.flt .mul f32 1 .rn false false).gives [a,b] c)
    (ha : (f32.ex false a).fin = true) (hb : (f32.ex false b).fin = true)
    (hl : 0 ≤ v[a]*v[b]) (hu : v[a]*v[b] ≤ 2^64) : SumEstimate 1 1 (v[a]*v[b]) c := by
  obtain ⟨hf,he,hn⟩ := f32_mul hg ha hb (by rw [abs_of_nonneg hl]; linarith)
  refine ⟨hl,by simpa,hf,hn hl,f32_nearest_zero hf he,he.trans ?_⟩
  rw [abs_of_nonneg hl,Nat.cast_one]
  exact max_le (by linarith) (by linarith)

private theorem magnitude (h : SumEstimate d n x a) (hd : d ≤ 2^16) (hn : n ≤ 2^16) :
    v[a] ≤ 1.01*x + n/2^149 ∧ v[a] ≤ 2^82 := by
  have hd' : (d:ℝ) ≤ 2^16 := by exact_mod_cast hd
  have hn' : (n:ℝ) ≤ 2^16 := by exact_mod_cast hn
  have h₀ : v[a] ≤ 1.01*x + n/2^149 := by
    linarith only [(abs_le.mp h.error).2,h.positive,mul_le_mul_of_nonneg_right hd' h.positive]
  exact ⟨h₀,by linarith only [h₀,hn',h.bound]⟩

theorem add (ha : SumEstimate d n x a) (hb : SumEstimate d m y b)
    (hg : (AluOp.flt .add f32 1 .rn false false).gives [a,b] c)
    (hd : d ≤ 2^16) (hn : n+m ≤ 2^16) : SumEstimate (d+1) (n+m+1) (x+y) c := by
  obtain ⟨h₁,h₁'⟩ := ha.magnitude hd (by omega)
  obtain ⟨h₂,h₂'⟩ := hb.magnitude hd (by omega)
  have hp := add_nonneg ha.nonneg hb.nonneg
  obtain ⟨hf,he,hp'⟩ := f32_add hg ha.finite hb.finite (by rw [abs_of_nonneg hp]; linarith)
  have hn' : (n:ℝ)+m ≤ 2^16 := by exact_mod_cast hn
  have he' := he.trans (max_le_add_of_nonneg (by positivity) (by positivity))
  rw [abs_of_nonneg hp,abs_le] at he'
  have h₃ := abs_le.mp ha.error
  have h₄ := abs_le.mp hb.error
  refine ⟨add_nonneg ha.positive hb.positive,?_,hf,hp' hp,?_,?_⟩
  · push_cast
    linarith only [ha.bound,hb.bound]
  · intro hz
    exact f32_nearest_zero hf he (by rw [ha.zero (by linarith [hb.positive,ha.positive]),
      hb.zero (by linarith [ha.positive,hb.positive]),zero_add])
  push_cast
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,h₃.1,h₃.2,h₄.1,h₄.2,hn',he'.1,he'.2]

#print axioms add

end SumEstimate
end Lachesis.Float
