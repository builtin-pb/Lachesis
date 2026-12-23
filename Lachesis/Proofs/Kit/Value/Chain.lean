import Proofs.Kit.Value.Dot

/-! # Iterating an MMA's one-cell arithmetic

The reduction passes the actual output word on as the next C. Chunks
advance through the two input vectors, leaving their packing to the
step lemma `Mma.cell`.
-/

namespace Lachesis.Numerics

open Lachesis.Float (Fmt f32)

def chain {k : Nat} (f : (a b : {xs : List Nat // xs.length = k}) → Nat → Option Nat)
    (a b : Nat → Nat) (c : Nat) : Nat → Option Nat
  | 0 => some c
  | j+1 => (chain f a b c j).bind
      (f ⟨(List.range k).map (fun i => a (k*j+i)),operand_length⟩
        ⟨(List.range k).map (fun i => b (k*j+i)),operand_length⟩)

/-- The reduction consults only the prefix covered by the requested chunks. -/
theorem chain_congr {k j c : Nat} {a a' b b' : Nat → Nat}
    {f : (a b : {xs : List Nat // xs.length = k}) → Nat → Option Nat}
    (ha : ∀ i < k*j, a i = a' i) (hb : ∀ i < k*j, b i = b' i) :
    chain f a b c j = chain f a' b' c j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Nat.mul_succ] at ha hb
    have chunk {x y : Nat → Nat} (h : ∀ i < k*j+k, x i = y i) :
        (List.range k).map (fun i => x (k*j+i)) = (List.range k).map (fun i => y (k*j+i)) :=
      List.map_congr_left fun i hi => h _ (Nat.add_lt_add_left (List.mem_range.mp hi) _)
    rw [chain,chain,ih (fun i hi => ha i (by omega)) (fun i hi => hb i (by omega))]
    exact congrArg (Option.bind _)
      (congrArg₂ f (Subtype.ext (chunk ha)) (Subtype.ext (chunk hb)))

/-- No D37 freedom along a single-precision accumulation starting from
zero on a dense path's inputs in range. The number of pieces is arbitrary within the
range given by the accumulator's exponent. -/
theorem chain_finite {f : Fmt} {k : Nat} {a b : Nat → Nat} {j : Nat}
    (hf : Dense f k) (hj : j ≤ 2^86)
    (ha : ∀ i < k*j, Operand f (a i))
    (hb : ∀ i < k*j, Operand f (b i)) :
    ∃ n, chain (dot ⟨.tc,f,f,f32,k,Env.b300,none,false⟩ blackwell [] []) a b 0 j = some n ∧
      (f32.ex false n).fin = true ∧ |((f32.ex false n).toRat : ℝ)| ≤ (j : ℝ)*(k*2^32) := by
  induction j with
  | zero => exact ⟨0,rfl,dot_zero.1,by rw [dot_zero.2]; simp⟩
  | succ j ih =>
    obtain ⟨n,hn,hn'⟩ := ih (by omega) (fun i hi => ha i (hi.trans (Nat.mul_lt_mul_of_pos_left j.lt_succ_self hf.pos))) (fun i hi => hb i (hi.trans (Nat.mul_lt_mul_of_pos_left j.lt_succ_self hf.pos)))
    rw [chain,hn,Option.bind_some]
    apply dot_finite hf _ _ hj hn'
    · intro w hw
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hw
      have : i < k := List.mem_range.mp hi
      exact ha (k*j+i) (by rw [Nat.mul_succ]; omega)
    · intro w hw
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hw
      have : i < k := List.mem_range.mp hi
      exact hb (k*j+i) (by rw [Nat.mul_succ]; omega)

#print axioms chain_congr
#print axioms chain_finite

end Lachesis.Numerics
