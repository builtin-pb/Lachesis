import Kernels.FA4Backward.Products
import Kernels.FA4Backward.Factor
import Kernels.FA4Backward.Accurate

/-! # From the messages of the backward pass to the error of a gradient

The two planes of the score tile correspond to the same pair. There is no
assumption of accuracy on an inactive score. A masked exponential needs
only a finite translated logarithm. For a padded key obtain the bounds on
the row from the first real key in that pair of blocks. -/

namespace Lachesis.Backward
open Front
open FA4Causal (value Eight G Half negInf)
open Lachesis.Float (bf16 f32)
open Numerics (Operand)

local notation "v[" x "]" => value f32 x
local notation "b[" x "]" => value bf16 x

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

variable {c : Call} {a : KLaunch} {T : Table} {y : Cell} {p z : Nat}

/-- Indices needed to find the score, including the final padded pair. -/
theorem term_indices (hy : y.Valid c) (hp : p ∈ labels c y) (hz : z < count c y) :
    let t := term c y p z
    t.h < c.channels .q ∧ t.i < c.queries ∧ t.j < c.padded .k ∧ firstQuery c t.j ≤ t.i ∧
      ∃ k, Relevant c y ⟨t.h,t.i,k⟩ := by
  have hi := hy.2.2.1
  have hh := hy.2.1
  by_cases hq : y.x = .q
  · rw [hq,Call.rows] at hi
    rw [hq] at hh
    obtain ⟨hj,hf⟩ := key_start hq hp
    simp only [count,depth,ite_eq_left hq] at hz
    simp only [term,ite_eq_left hq]
    refine ⟨hh,hi,?_,?_,256*p,hi,hj,hf,?_⟩
    · unfold Call.padded Call.pairs; omega
    · unfold firstQuery at hf ⊢; omega
    simp [hq]
  have hk : y.i < c.keys := by
    cases hx : y.x <;> simp [hx,Call.rows] at hq hi <;> exact hi
  have hn : y.h < c.heads := by
    cases hx : y.x <;> simp [hx,Call.channels] at hq hh <;> exact hh
  have hr := term_relevant hy hp hz (by simp [term,hq,hk])
  simp only [term,ite_eq_right hq] at hr ⊢
  simp only [labels,List.mem_range,additions,ite_eq_right hq] at hp
  refine ⟨?_,hr.1,?_,hr.2.2.1,y.i,hr⟩
  · rw [Call.channels]; omega
  · unfold Call.padded Call.pairs; omega

private theorem pad_value {b h j : Nat} (hj : c.keys ≤ j) : Small c a .v b h j 8 := by
  intro e _
  have h0 : input c a .v b h j e = 0 := ite_eq_left ⟨.inr rfl,hj⟩
  rw [number,h0]
  refine ⟨by decide +kernel,?_⟩
  norm_num [value,show bf16.ex false 0 = .num false 0 1 (-133) from rfl,Float.Ex.toRat]

private theorem masked_log {b h i : Nat} (prep : Prepared c a T b h i)
    (hl : savedLog c a b h i = negInf ∨
      (f32.ex false (savedLog c a b h i)).fin ∧ |v[savedLog c a b h i]| ≤ 2^126) :
    (f32.ex false (T.log₂ b h i)).fin := by
  by_cases hn : savedLog c a b h i = negInf
  · have h := prep.1
    rw [ite_eq_left hn] at h
    rw [h]; decide +kernel
  obtain ⟨hf,hb⟩ := hl.resolve_left hn
  exact (Probability.log_error prep hf hb).1

private theorem prob_error {t : Term} {score neg arg pw : Nat}
    (hc : c.Sizes) (hm : Moderate c a y)
    (rel : t.j < c.keys → Relevant c y t)
    (anchor : ∃ k, Relevant c y ⟨t.h,t.i,k⟩)
    (prep : Prepared c a T y.b t.h t.i)
    (hs : Eight (input c a .k y.b (t.h/8) t.j) (input c a .q y.b t.h t.i) 0 score)
    (hn : G .neg [T.log₂ y.b t.h t.i] neg)
    (ha : G .fma [if keep c t.i t.j then score else negInf,0x3e0293ee,neg] arg)
    (he : Float.Holds .ex2 true [arg] pw) :
    (f32.ex false pw).fin ∧ |v[pw]| ≤ 21/10 ∧
    (if keep c t.i t.j then
      let p := probability c a y.b t.h t.i t.j
      let d := logError c a y.b t.h t.i +
        86*u*max 1 (scale₂ * size (number c a .q y.b t.h t.i) (number c a .k y.b (t.h/8) t.j)) +
        u*|logZ c a y.b t.h t.i|
      |v[pw] - p| ≤ p*((1+6*u)*2^d - 1) + 2*f
    else v[pw] = 0) := by
  by_cases keep' : keep c t.i t.j
  · rw [ite_eq_left keep'] at ha ⊢
    have hj : t.j < c.keys := (of_decide_eq_true (show decide
      (t.j < c.keys ∧ t.j+c.queries ≤ t.i+c.keys) = true from keep')).1
    obtain ⟨hq,hk,_,bounds⟩ := hm t (rel hj)
    rw [ite_eq_left keep'] at bounds
    obtain ⟨⟨lf,lb⟩,le,all⟩ := bounds
    obtain ⟨fl,el⟩ := Probability.log_error prep lf lb
    obtain ⟨fz,ez,prob⟩ := Probability.exponent (a := a) (b := y.b) (h := t.h)
      hc keep' (fun j hj hj' => (all j hj hj').2.2)
    obtain ⟨fs,bs,es⟩ := score_bound hs hq hk
    obtain ⟨fa,ea,da⟩ := Probability.argument fs fl hn ha bs es el fz (all _ hj keep').2.2 le
    exact Probability.exp_error he fa ea da (sub_nonpos.mpr ez) prob
  rw [ite_eq_right keep'] at ha ⊢
  obtain ⟨k,hk⟩ := anchor
  have hx := (hm _ hk).2.2.2
  have hf : (f32.ex false (T.log₂ y.b t.h t.i)).fin := by
    apply masked_log prep
    split at hx
    · exact .inr hx.1
    exact hx
  have fnn := (Probability.neg_exact hn hf).1
  have har := Float.f32_fma_masked ha (by decide +kernel) fnn
  rw [har] at he
  have eq := Float.Holds.ex2_masked' he
  rw [eq,show v[0] = 0 from Float.f32_zero]
  exact ⟨by decide +kernel,by norm_num,rfl⟩

/-- One pair through the last conversion before it enters an MMA. The V
case can ignore the entire path through dP, including an arbitrary NaN. -/
theorem pair_error {t : Term} (hc : c.Sizes) (hm : Moderate c a y)
    (rel : t.j < c.keys → Relevant c y t)
    (anchor : ∃ k, Relevant c y ⟨t.h,t.i,k⟩)
    (prep : Prepared c a T y.b t.h t.i)
    (pair : Pair c a T y.b t.h t.i t.j) :
    let x := (if y.x = .v then T.prob else T.ds) y.b t.h t.i t.j
    Operand bf16 x ∧ |b[x] - factor c a y t| ≤ allowance c a y t := by
  obtain ⟨score,gv,neg,arg,pw,diff,d,hs,hg,hn,ha,he,half,sub,mul,hd⟩ := pair
  obtain ⟨fp,bp,ep⟩ := prob_error hc hm rel anchor prep hs hn ha he
  have nonneg : 0 ≤ probability c a y.b t.h t.i t.j := by
    have pos (k) : 0 ≤ weight c a y.b t.h t.i k := by unfold weight; split <;> positivity
    exact div_nonneg (pos _) (Finset.sum_nonneg fun k _ => pos k)
  by_cases hv : y.x = .v
  · obtain ⟨op,zero,err⟩ := Factor.prob fp bp half
    simp only [ite_eq_left hv,factor,allowance,mul_one]
    refine ⟨op,?_⟩
    by_cases h : keep c t.i t.j
    · rw [ite_eq_left h] at ep ⊢
      exact err _ _ nonneg ep
    rw [ite_eq_right h] at ep
    simp [h,zero ep,probability,weight]
  obtain ⟨k,hk⟩ := anchor
  have rows := (hm _ hk).2.2.1
  rw [ite_eq_right hv] at rows
  have small : Small c a .v y.b (t.h/8) t.j 8 := by
    by_cases hj : t.j < c.keys
    · have bounds := (hm t (rel hj)).2.2.1
      rw [ite_eq_right hv] at bounds
      exact bounds.2.2
    exact pad_value (le_of_not_gt hj)
  obtain ⟨fg,bg,ft,bt,eg⟩ := tangent_bound prep hg rows.1 rows.2.1 small
  obtain ⟨op,zero,err⟩ := Factor.ds fp bp fg bg ft bt sub mul hd
  simp only [ite_eq_right hv,factor,allowance]
  refine ⟨op,?_⟩
  by_cases h : keep c t.i t.j
  · rw [ite_eq_left h] at ep ⊢
    exact err _ _ _ _ nonneg ep eg
  rw [ite_eq_right h] at ep
  simp [h,zero ep,probability,weight]

variable {Th E : Type} {host : HostProgram (Nat × Nat) (Option Nat × Loc)}
  {X : Exec (ids Th (Nat × Nat) (Nat × Nat) (Option Nat × Loc) host) E}

theorem Statistics.accurate {w : Nat → Nat} (stats : Statistics c a X T)
    (hc : c.Sizes) (hy : y.Valid c)
    (hw : ∀ p ∈ labels c y, Partial c a T y p (w p)) :
    Accurate c a y w := by
  apply Backward.accurate hc hy
  intro hm
  apply Partial.accurate hc hy hm hw
  intro p hp z hz
  obtain ⟨hh,hi,hj,start,anchor⟩ := term_indices hy hp hz
  obtain ⟨prep,_,_,cells⟩ := stats _ hy.1 _ hh _ hi
  exact pair_error hc hm (term_relevant hy hp hz) anchor prep (cells _ hj start)

/-- From rounded operations and coherence order, with no range hypothesis
on intermediate words. -/
theorem Statistics.gradient {w : Nat → Nat} {r z : Nat} (stats : Statistics c a X T)
    (hc : c.Sizes) (hy : y.Valid c)
    (hw : ∀ p ∈ labels c y, Partial c a T y p (w p))
    (coll : Collected c a X y w r) (acc : Final a X (accumulator c y) 4 r)
    (conv : Converts y.x r z)
    (out : Final a X (c.matrix (.result y.x) y.b y.h y.i y.e) 2 z) :
    GradientWord c a X T y :=
  ⟨Partition.unscaled_eq hc hy a,w,r,z,hw,coll,acc,conv,out,stable c a y w,stats.accurate hc hy hw⟩

end Lachesis.Backward

#print axioms Lachesis.Backward.Statistics.accurate
#print axioms Lachesis.Backward.Statistics.gradient
