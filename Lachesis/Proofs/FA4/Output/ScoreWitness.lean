import Proofs.FA4.Output.Statement
import Proofs.Kit.Value.Chain

/-! # A check on the proposed score estimate

D15 aligns significands by raw exponents. A subnormal half can set the
window much higher than its magnitude suggests. Use the same reduction as
`scoreBits`, with one nonzero group of sixteen and arbitrary zero padding.
This witnesses why the score size (`charge`, `size` in Statement.lean) must
floor each nonzero operand at `2⁻¹⁴` rather than sum absolute products,
independent of execution and of the later output claim.
-/

namespace Lachesis.FA4.Out

open Lachesis.Float (f16 f32)

private def key (i : Nat) := if i = 0 then 0x3c00 else if i < 16 then 0x100 else 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
private theorem padded (j : Nat) :
    Numerics.chain (Numerics.dot ⟨.tc,f16,f16,f32,f32,16,Env.b300,none,false⟩ Numerics.blackwell [] [])
      (fun _ => 1) key 0 (j+1) = some 0x33800000 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Numerics.chain,ih,Option.bind_some]
    have hk : (⟨(List.range 16).map (fun i => key (16*(j+1)+i)),Numerics.operand_length⟩ :
        {xs : List Nat // xs.length = 16}) = ⟨List.replicate 16 0,rfl⟩ := by
      apply Subtype.ext
      change (List.range 16).map (fun i => key (16*(j+1)+i)) = _
      rw [show (fun i => key (16*(j+1)+i)) = (fun _ => 0) by
        funext i; simp [key,show ¬16*(j+1)+i < 16 by omega]]
      rfl
    rw [hk]
    rfl

private theorem two_terms (f : Nat → ℝ) (hf : f 0 = 0) :
    ∑ i ∈ Finset.range 128, f (key i) = f 0x3c00 + 15 * f 0x100 := by
  rw [show 128 = (15+112)+1 from rfl,Finset.sum_range_succ',Finset.sum_range_add]
  have h₁ (i : Nat) (hi : i ∈ Finset.range 15) : f (key (i+1)) = f 0x100 := by
    have := Finset.mem_range.mp hi
    simp [key,show i+1 < 16 by omega]
  have h₂ (i : Nat) (_ : i ∈ Finset.range 112) : f (key (15+i+1)) = 0 := by
    simp [key,show ¬15+i+1 < 16 by omega,hf]
  rw [Finset.sum_congr rfl h₁,Finset.sum_congr rfl h₂,add_comm]
  simp [key,Finset.sum_const]

set_option maxRecDepth 8192 in
/-- One product of size 2⁻²⁴ sets a 2⁻³⁹ grid. Fifteen products of
size 2⁻⁴⁰ disappear, violating S1 at an admissible scaled size. -/
theorem subnormal_score :
    let x : Numerics.Key := ⟨.tc,f16,f16,f32,f32,16,Env.b300,none,false⟩
    let k := fun i : Nat => if i = 0 then 0x3c00 else if i < 16 then 0x100 else 0
    let s := ∑ i ∈ Finset.range 128, val f16 1 * val f16 (k i)
    let A := ∑ i ∈ Finset.range 128, |val f16 1 * val f16 (k i)|
    let c := val f32 0x50000000
    Numerics.chain (Numerics.dot x Numerics.blackwell [] []) (fun _ => 1) k 0 8 = some 0x33800000 ∧
    (f32.ex false 0x50000000).pos ∧ (f16.ex false 1).fin ∧
    (∀ i, (f16.ex false (k i)).fin = true) ∧ c * A ≤ 513 ∧
    c * |val f32 0x33800000 - s| = 15 / 128 ∧
    (84.2 : ℝ) / 2 ^ 24 * 513 < c * |val f32 0x33800000 - s| := by
  refine ⟨padded 7,rfl,rfl,fun i => ?_,?_⟩
  · dsimp only
    split_ifs <;> rfl
  have hz : val f16 0 = 0 := by
    rw [val,show f16.ex false 0 = .num false 0 1 (-24) from rfl]
    simp [Float.Ex.toRat]
  have hq : f16.ex false 1 = .num false 1 1 (-24) := rfl
  have hk : f16.ex false 0x3c00 = .num false 1024 1 (-10) := rfl
  have ht : f16.ex false 0x100 = .num false 256 1 (-24) := rfl
  have hc : f32.ex false 0x50000000 = .num false (2^23) 1 10 := rfl
  have hd : f32.ex false 0x33800000 = .num false (2^23) 1 (-47) := rfl
  have ha := two_terms (fun n => |val f16 1 * val f16 n|) (by simp [hz])
  have hs := two_terms (fun n => val f16 1 * val f16 n) (by simp [hz])
  unfold key at ha hs
  rw [ha,hs]
  norm_num [val,hq,hk,ht,hc,hd,Float.Ex.toRat,abs_of_neg]

#print axioms subnormal_score

end Lachesis.FA4.Out
