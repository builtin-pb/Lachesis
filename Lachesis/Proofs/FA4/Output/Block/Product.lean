import Proofs.FA4.Output.Block.Sum
import Proofs.FA4.Output.Row.Induction
import Proofs.Kit.Value.ChainError

/-!
# A numerical step with the actual PV input word

The final piece of the preceding PV group is multiplied by the
new factor before the first piece of this group, or carried unchanged
when the ballot skips correction. In either case D15 starts from C.
An inactive key needs an in-range operand but no column magnitude bound.
When both previous accumulators vanish we may use the new reference
with mathematical factor one, even when the actual factor is zero.
-/

namespace Lachesis.FA4.Out.Online

open Lachesis.Float (Fmt f32 f16 bf16)
open Softmax (single RowSum)
open Finset (range)

variable {o C a : Nat}

private theorem correction (hf : (f32.ex false o).fin = true)
    (ho : |val f32 o| ≤ 2^45) (ha : (f32.ex false a).fin = true)
    (hl : 0 ≤ val f32 a) (hu : val f32 a ≤ 1)
    (hc : (a = 0x3f800000 ∧ C = o) ∨ (single .mul).gives [o,a] C) :
    ((f32.ex false C).fin = true ∧ |val f32 C| ≤ 2^125) ∧
      (val f32 o = 0 → val f32 C = 0) ∧
      |val f32 C-val f32 a*val f32 o| ≤ |val f32 a*val f32 o|/2^24 + 1/2^150 := by
  rcases hc with ⟨rfl,rfl⟩|hc
  · rw [show val f32 0x3f800000 = 1 from Float.f32_one,one_mul,sub_self,abs_zero]
    exact ⟨⟨hf,ho.trans (by norm_num)⟩,id,by positivity⟩
  have h₀ : |val f32 o*val f32 a| ≤ 2^45 := by
    rw [abs_mul,abs_of_nonneg hl]
    exact (mul_le_of_le_one_right (abs_nonneg _) hu).trans ho
  obtain ⟨hf',he,-⟩ := Float.f32_mul hc hf ha (h₀.trans (by norm_num))
  rw [mul_comm (val f32 a)]
  have hh : |val f32 C-val f32 o*val f32 a| ≤ |val f32 o*val f32 a|/2^24+1/2^150 :=
    he.trans (max_le_add_of_nonneg (by positivity) (by positivity))
  exact ⟨⟨hf',by linarith only [h₀,hh,abs_sub_abs_le_abs_sub (val f32 C) (val f32 o*val f32 a)]⟩,
    fun hz => Float.f32_nearest_zero hf' he (by change val f32 o * _ = _; rw [hz,zero_mul]),hh⟩

variable {f : Fmt} {δ : Precision} {n b z prev total : Nat} {P p V : Nat → Nat} {s : Nat → ℝ} {κ M r r' : ℝ}

theorem Steps.block
    (h : Steps δ n s (fun j => val f (V j)) κ M z (b+128) r (val f32 prev) (val f32 o))
    (hz : z+1 ≤ 8192) (hk : 0 ≤ κ) (hu : κ ≤ 2^10)
    (hm : 0 ≤ M) (hm' : M ≤ 2^15)
    (hfmt : f = f16 ∧ δ.absolute = 1/2^25 ∨ f = bf16 ∧ 1/2^104 ≤ M)
    (hf : ∀ j, Numerics.Operand f (V j))
    (hv : ∀ j < n, |val f (V j)| ≤ M)
    (hl : (f32.ex false prev).fin = true) (h₀ : z = 0 → val f32 prev = 0)
    (ho : (f32.ex false o).fin = true)
    (ha : (f32.ex false a).fin = true) (hal : 0 ≤ val f32 a) (hau : val f32 a ≤ 1)
    (hg : Move (r'-r) (val f32 a) ∨ r' = r ∧ val f32 prev = 0 ∧ val f32 o = 0)
    (hc : (a = 0x3f800000 ∧ C = o) ∨ (single .mul).gives [o,a] C)
    (hs : RowSum (z == 0) prev a P total)
    (hP : ∀ k < 128, P k < 2^32 ∧ (f32.ex false (P k)).fin = true ∧
      0 ≤ val f32 (P k) ∧ val f32 (P k) ≤ 257)
    (hp : ∀ k < 128, Numerics.Operand f (p k) ∧ 0 ≤ val f (p k) ∧
      (val f (p k) ≠ 0 → b+k < n))
    (hw : Probabilities δ n b s r' κ (fun k => val f32 (P k)) (fun k => val f (p k))) :
    (f32.ex false total).fin = true ∧
    ∃ w, Numerics.chain (Numerics.dot ⟨.tc,f,f,f32,f32,16,Env.b300,none,false⟩ Numerics.blackwell [] [])
      p (fun k => V (b+k)) C 8 = some w ∧ (f32.ex false w).fin = true ∧
      Steps δ n s (fun j => val f (V j)) κ M (z+1) b r' (val f32 total) (val f32 w) ∧
      (n ≤ b → val f32 prev = 0 → val f32 o = 0 → val f32 total = 0 ∧ val f32 w = 0) := by
  obtain ⟨h₁,h₂,h₃⟩ := h.bounds (by omega) hk hu hm hm' hv
  obtain ⟨hC,hczero,he⟩ := correction ho h₃ ha hal hau hc
  obtain ⟨hfin,hpos,htzero,herr⟩ := hs.error hl ha (mul_nonneg h₁ hal)
    ((mul_le_of_le_one_right h₁ hau).trans (h₂.trans (by norm_num))) (fun e => h₀ (beq_iff_eq.mp e)) hP
  obtain ⟨w,hc',hf',hsize,hpv⟩ := Numerics.chain_pv (a := p) (b := fun k => V (b+k)) (j := 8)
    hfmt δ.nonneg (fun k h => (hp k h).1) (fun k _ => hf _) hC (by decide) hm
    (fun k h => (hp k h).2.1) (fun k h h' => hv _ ((hp k h).2.2 h'))
  rw [Nat.cast_ofNat,show (10:ℝ)*8 = 80 by norm_num] at hpv
  refine ⟨hfin,w,hc',hf',?_,?_⟩
  · rcases hg with hg|⟨rfl,hp₀,ho₀⟩
    · exact .step h hg hw hpos herr he hsize hpv
    · refine .step (a:=1) (C:=val f32 C) h (.inl ⟨sub_self _,rfl⟩) hw hpos ?_ ?_ hsize hpv
      · simpa only [hp₀,mul_zero] using herr
      · simpa only [ho₀,mul_zero] using he
  · intro hn hprev ho'
    have zeros (i) (hi : i ∈ range 128) : val f32 (P i) = 0 ∧ val f (p i) = 0 := by
      have hcol := hw.columns _ (Finset.mem_range.mp hi)
      rw [ite_eq_right (by omega : ¬ b+i < n)] at hcol
      exact hcol
    refine ⟨htzero ?_,abs_nonpos_iff.mp (hsize.trans ?_)⟩
    · rw [hprev,mul_zero,zero_add]
      exact Finset.sum_eq_zero fun i hi => (zeros i hi).1
    · change |val f32 C| + (∑ i ∈ range 128, val f (p i)*|val f (V (b+i))|) ≤ 0
      rw [hczero ho',abs_zero,zero_add]
      exact le_of_eq (Finset.sum_eq_zero fun i hi => by rw [(zeros i hi).2,zero_mul])

#print axioms Steps.block

end Lachesis.FA4.Out.Online
