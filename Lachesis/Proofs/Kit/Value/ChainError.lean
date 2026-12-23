import Proofs.Kit.Value.Chain
import Proofs.Kit.Value.Round.Convert

/-! # Error over a chain of Blackwell dot products

S bounds the total input magnitude. For window alignment alone, each
chunk may need the extra allowance R and each active product may need
an extra U. The latter sum only over the chunk where they are charged.
No truncation can increase the bound on a prefix, so errors add.
-/

namespace Lachesis.Numerics

open Lachesis.Float (Fmt f16 bf16 f32)
open Finset (range)

variable {f : Fmt} {k : Nat}

private theorem in_chunk {a : Nat → Nat} {j : Nat}
    (ha : ∀ i < k*(j+1), Operand f (a i)) :
    ∀ w ∈ (List.range k).map (fun i => a (k*j+i)), Operand f w := by
  intro w hw
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hw
  exact ha _ (by have := List.mem_range.mp hi; rw [Nat.mul_succ]; omega)

private theorem split_sum (j : Nat) (x : Nat → ℝ) :
    ∑ i ∈ range (k*(j+1)), x i =
      (∑ i ∈ range (k*j), x i) + ∑ i ∈ range k, x (k*j+i) := by
  rw [Nat.mul_succ,Finset.sum_range_add]

theorem chain_error {a b : Nat → Nat} {c j : Nat} {S R : ℝ} {U : Nat → ℝ}
    (hw : Dense f k) (hfloor : f.exponentBias + f.fracWidth ≤ 64 ∨ (2:ℝ)^(-126:ℤ) ≤ S)
    (ha : ∀ i < k*j, Operand f (a i))
    (hb : ∀ i < k*j, Operand f (b i))
    (hc : (f32.ex false c).fin = true ∧ |((f32.ex false c).toRat : ℝ)| ≤ 2^125)
    (hj : j ≤ 2^85) :
    let A := fun i => ((f.ex false (a i)).toRat : ℝ)
    let B := fun i => ((f.ex false (b i)).toRat : ℝ)
    let C := ((f32.ex false c).toRat : ℝ)
    |C| + (∑ i ∈ range (k*j), |A i * B i|) ≤ S →
    0 ≤ R → (∀ i < k*j, 0 ≤ U i) →
    (∀ i < k*j, A i ≠ 0 → B i ≠ 0 → place f (A i) * place f (B i) ≤ S + U i + R) →
    ∃ d, chain (dot ⟨.tc,f,f,f32,k,Env.b300,none,false⟩ blackwell [] []) a b c j = some d ∧
      (f32.ex false d).fin = true ∧ |((f32.ex false d).toRat : ℝ)| ≤ 2^125 + j*(k*2^32) ∧
      |((f32.ex false d).toRat : ℝ)| ≤ |C| + (∑ i ∈ range (k*j), |A i * B i|) ∧
      |((f32.ex false d).toRat : ℝ) - (C + ∑ i ∈ range (k*j), A i * B i)| ≤
        ((k+4)*j/2^25)*S + (k/2^25) * ((∑ i ∈ range (k*j), U i) + j*R) := by
  induction j with
  | zero =>
    intro A B C _ _ _ _
    exact ⟨c,rfl,hc.1,by simpa using hc.2,by simp [C],by simp [C]⟩
  | succ j ih =>
    intro A B C hs hr hu hB
    have more : k*(j+1) = k*j+k := Nat.mul_succ ..
    rw [split_sum] at hs
    let P := fun i => A i * B i
    let S' := ∑ i ∈ range k, |P (k*j+i)|
    let U' := ∑ i ∈ range k, U (k*j+i)
    have hs' : 0 ≤ S' := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hu' : 0 ≤ U' :=
      Finset.sum_nonneg fun i hi => hu _ (by have := Finset.mem_range.mp hi; omega)
    have hp : |C| + ∑ i ∈ range (k*j), |A i * B i| ≤ S := by
      rw [← add_assoc] at hs
      exact (le_add_of_nonneg_right hs').trans hs
    obtain ⟨n,hn,hf,hn',hm,he⟩ := ih (fun i hi => ha i (by omega)) (fun i hi => hb i (by omega))
      (by omega) hp hr (fun i hi => hu i (by omega)) (fun i hi => hB i (by omega))
    let N := ((f32.ex false n).toRat : ℝ)
    have hn'' : |N| ≤ 2^126 := by
      have h : (j:ℝ) ≤ 2^85 := by exact_mod_cast (by omega : j ≤ 2^85)
      have wide : (k:ℝ) ≤ 64 := by exact_mod_cast hw.small
      have : (j:ℝ)*(k*2^32) ≤ 2^85*(64*2^32) := by gcongr
      exact hn'.trans (by linarith)
    obtain ⟨d,hd,hf',hd',hm',-,he'⟩ := dot_error
      (a:=⟨_,operand_length (elem:=fun i => a (k*j+i))⟩)
      (b:=⟨_,operand_length (elem:=fun i => b (k*j+i))⟩) (c:=n) hw (in_chunk ha) (in_chunk hb) ⟨hf,hn''⟩
    simp only [List.zip_map',List.map_map,Function.comp_def,← List.sum_toFinset _ List.nodup_range,
      List.toFinset_range] at hd' hm' he'
    have hw : |N| + S' ≤ S := by
      rw [← add_assoc] at hs
      exact (add_le_add_left hm _).trans hs
    have ht := he' S (S + U' + R) hw
      ((le_add_of_nonneg_right hu').trans (le_add_of_nonneg_right hr))
    have hδ : |((f32.ex false d).toRat : ℝ) - (N + ∑ i ∈ range k, P (k*j+i))| ≤
        k * (S + U' + R) / 2^25 + S / 2^23 := by
      apply ht
      intro p hp'
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp'
      have h := List.mem_range.mp hi
      have hi' : U (k*j+i) ≤ U' := Finset.single_le_sum
        (f:=fun r => U (k*j+r)) (fun r h => hu _ (by have := Finset.mem_range.mp h; omega))
        (Finset.mem_range.mpr h)
      intro ha' hb'
      refine ⟨?_,(hB _ (by omega) ha' hb').trans (add_le_add_left (add_le_add_right hi' _) _)⟩
      rcases hfloor with small|hS
      · have hi₀ : k*j+i < k*(j+1) := by omega
        have gap {x : Nat} (hx : (f.ex false x).fin = true) (ne : ((f.ex false x).toRat : ℝ) ≠ 0) : (2:ℝ)^(-63:ℤ) ≤ |((f.ex false x).toRat : ℝ)| :=
          (zpow_le_zpow_right₀ (by norm_num) (by omega)).trans ((Float.Fmt.gap hx).resolve_left ne)
        have hg₁ := gap (ha _ hi₀).fin ha'
        have hg₂ := gap (hb _ hi₀).fin hb'
        have he₁ : |P (k*j+i)| ≤ S' := Finset.single_le_sum
          (f:=fun r => |P (k*j+r)|) (fun r _ => abs_nonneg _) (Finset.mem_range.mpr h)
        unfold P A B at he₁
        rw [abs_mul] at he₁
        rw [show (2:ℝ)^(-126:ℤ) = 2^(-63:ℤ)*2^(-63:ℤ) by norm_num]
        linarith only [hw,abs_nonneg N,he₁,mul_le_mul hg₁ hg₂ (by positivity) (abs_nonneg _)]
      · exact hS
    rw [chain,hn,Option.bind_some,split_sum,split_sum,split_sum]
    refine ⟨d,hd,hf',?_,?_,?_⟩
    · apply hm'.trans
      push_cast
      linarith only [hd',hn']
    · rw [← add_assoc]
      exact hm'.trans (add_le_add_left hm _)
    · rw [← add_assoc C]
      refine (abs_sub_le _ (N + ∑ i ∈ range k, P (k*j+i)) _).trans ?_
      change |((f32.ex false d).toRat : ℝ) - (N + ∑ i ∈ range k, P (k*j+i))| +
        |N + (∑ i ∈ range k, P (k*j+i)) -
          (C + (∑ i ∈ range (k*j), P i) + ∑ i ∈ range k, P (k*j+i))| ≤ _
      rw [add_sub_add_right_eq_sub]
      refine (add_le_add hδ he).trans ?_
      change _ + _ ≤ ((k+4)*((j+1 : Nat):ℝ)/2^25)*S + (k/2^25) *
        ((∑ i ∈ range (k*j), U i) + U' + ((j+1 : Nat):ℝ)*R)
      push_cast
      linarith only [hw]

/-- In a PV chain a zero weight still needs a finite operand.
For binary16 the nonzero V gap gives both a relative and an absolute
window charge. For bfloat16, the 2⁻¹²⁶ place and f32 underflow fit
inside the per-chunk column allowance for M ≥ 2⁻¹⁰⁴. The term
2048 ε pays for a V leading place of 2⁻¹⁴ on half. In bf16 the
column allowance alone covers it. -/
theorem chain_pv {a b : Nat → Nat} {c j : Nat} {M ε : ℝ}
    (hw : f = f16 ∧ ε = 1/2^25 ∨ f = bf16 ∧ 1/2^104 ≤ M) (hε : 0 ≤ ε)
    (ha : ∀ i < 16*j, Operand f (a i))
    (hb : ∀ i < 16*j, Operand f (b i))
    (hc : (f32.ex false c).fin = true ∧ |((f32.ex false c).toRat : ℝ)| ≤ 2^125)
    (hj : j ≤ 2^85) (hM : 0 ≤ M) :
    let P := fun i => ((f.ex false (a i)).toRat : ℝ)
    let V := fun i => ((f.ex false (b i)).toRat : ℝ)
    let C := ((f32.ex false c).toRat : ℝ)
    let T := ∑ i ∈ range (16*j), P i
    let X := ∑ i ∈ range (16*j), P i * |V i|
    (∀ i < 16*j, 0 ≤ P i) → (∀ i < 16*j, P i ≠ 0 → |V i| ≤ M) →
    ∃ d, chain (dot ⟨.tc,f,f,f32,16,Env.b300,none,false⟩ blackwell [] []) a b c j = some d ∧
      (f32.ex false d).fin = true ∧ |((f32.ex false d).toRat : ℝ)| ≤ |C| + X ∧
      |((f32.ex false d).toRat : ℝ) - (C + ∑ i ∈ range (16*j), P i * V i)| ≤
        (10*j/2^24)*(|C| + X) + min (ε*T/2^10) (X/2^11) + j/2^25 * M := by
  intro P V C T X hp hv
  let U := fun i => min (2048*ε*P i) (1024*(P i*|V i|))
  have hu (i) (hi : i < 16*j) : 0 ≤ U i := by
    have := hp i hi
    unfold U
    positivity
  have hs : ∑ i ∈ range (16*j), |P i * V i| = X :=
    Finset.sum_congr rfl fun i hi => by rw [abs_mul,abs_of_nonneg (hp i (Finset.mem_range.mp hi))]
  have ht : 16/2^25 * (∑ i ∈ range (16*j), U i) ≤ min (ε*T/2^10) (X/2^11) := by
    apply le_min
    · have h := Finset.sum_le_sum (s := range (16*j)) (fun i _ => show U i ≤ 2048*ε*P i from min_le_left ..)
      rw [← Finset.mul_sum] at h
      unfold T
      linarith only [h]
    · have h := Finset.sum_le_sum (s := range (16*j))
        (fun i _ => show U i ≤ 1024*(P i*|V i|) from min_le_right ..)
      rw [← Finset.mul_sum] at h
      unfold X
      linarith only [h]
  have single (i) (hi : i < 16*j) : P i * |V i| ≤ X :=
    Finset.single_le_sum (f := fun k => P k * |V k|)
      (fun k hk => mul_nonneg (hp k (Finset.mem_range.mp hk)) (abs_nonneg _)) (Finset.mem_range.mpr hi)
  rcases hw with ⟨rfl,rfl⟩|⟨rfl,hgap⟩
  · have hplace (i : Nat) (hi : i < 16*j) (hz : P i ≠ 0) (hn : V i ≠ 0) :
        place f16 (P i) * place f16 (V i) ≤ |C| + X + U i + M / 16 := by
      rw [place,place,show (2:ℝ) ^ (1 - (f16.exponentBias:ℤ)) = 1/2^14 by
        rw [show f16.exponentBias = 15 from rfl]; norm_num]
      have h := hp i hi
      have hg : 1/2^24 ≤ |V i| := (Float.f16_gap (hb i hi).fin).resolve_left hn
      have h₁ : max |P i| (1/2^14) ≤ P i + 1/2^14 := by
        rw [abs_of_nonneg h]
        exact max_le_add_of_nonneg h (by positivity)
      have h₂ : max |V i| (1/2^14) ≤ 1024*M := by
        apply max_le <;> linarith only [hg,hv i hi hz]
      have h₃ := mul_le_mul_of_nonneg_left
        (max_le_add_of_nonneg (abs_nonneg (V i)) (by norm_num : (0:ℝ) ≤ 1/2^14)) h
      have he : U i = 2048*(1/2^25)*P i := min_eq_left (by linarith only [mul_le_mul_of_nonneg_left hg h])
      rw [he]
      refine (mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ max |V i| (1/2^14))).trans ?_
      linarith only [single i hi,h₂,h₃,abs_nonneg C]
    obtain ⟨d,hd,hf,_,hm,he⟩ := chain_error (U:=U) (R:=M/16) (S:=|C| + X)
      (by decide) (.inl (by decide)) ha hb hc hj (by rw [hs]) (by positivity) hu hplace
    refine ⟨d,hd,hf,hm.trans_eq (by rw [hs]),he.trans ?_⟩
    linarith only [ht]
  · have hx : 0 ≤ X := by rw [← hs]; exact Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hplace (i : Nat) (hi : i < 16*j) (hz : P i ≠ 0) (_ : V i ≠ 0) :
        place bf16 (P i) * place bf16 (V i) ≤ |C| + X + 2^(-126:ℤ) + U i + M/32 := by
      have h := hp i hi
      have h₁ : place bf16 (P i) ≤ P i + 2^(-126:ℤ) := by
        unfold place
        rw [abs_of_nonneg h]
        exact max_le_add_of_nonneg h (by positivity)
      have h₂ : place bf16 (V i) ≤ |V i| + 2^(-126:ℤ) :=
        max_le_add_of_nonneg (abs_nonneg _) (by positivity)
      have hp' : |P i| ≤ 2^16 := (ha i hi).bound
      have hv' : |V i| ≤ 2^16 := (hb i hi).bound
      refine (mul_le_mul h₁ h₂ (by unfold place; positivity) (by positivity)).trans ?_
      linarith only [single i hi,hgap,hu i hi,abs_nonneg C,hv',hp',le_abs_self (P i)]
    obtain ⟨d,hd,hf,_,hm,he⟩ := chain_error (U:=U) (R:=M/32) (S:=|C| + X + 2^(-126:ℤ))
      (by decide) (.inr (le_add_of_nonneg_left (add_nonneg (abs_nonneg _) hx))) ha hb hc hj
      (by rw [hs]; exact le_add_of_nonneg_right (by positivity)) (by positivity) hu hplace
    refine ⟨d,hd,hf,hm.trans_eq (by rw [hs]),he.trans ?_⟩
    linarith only [ht,mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg (α:=ℝ) j)]

#print axioms chain_error
#print axioms chain_pv

end Lachesis.Numerics
