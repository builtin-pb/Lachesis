import Kernels.FA4SplitContext.PartialSum
import Kernels.FA4Causal.Num

/-! # The four packed accumulation registers of the softmax lane

Each instruction updates two independent FP32 strands. Only the first
pair can have a seed. The final scalar instruction joins the two lanes.
-/

namespace Lachesis.FA4SplitContext.Partial
open FA4Causal (G Adds)
open FA4Causal.V (add2 two pack_parts)
open Flow

def Seed (z : Option Nat) (p : Nat → Nat) (i x : Nat) : Prop :=
  match z, i with
  | some v, 0 => G .add [v,p 0] x
  | some _, 1 => G .add [0,p 1] x
  | _, i => x = p i

structure Strands (z : Option Nat) (p : Nat → Nat) (A : Nat → Nat → Nat)
    (u v t w : Nat) : Prop where
  start : ∀ k < 4, ∀ i < 2, Seed z p (2*k+i) (bits (A 0 k) (32*i) 32)
  next : ∀ j < 7, ∀ k < 4, ∃ y,
    (AluOp.pack 32).gives [p (8*(j+1)+2*k),p (8*(j+1)+2*k+1)] y = true ∧
    add2.gives [A j k,y] (A (j+1) k) = true
  left : add2.gives [A 7 0,A 7 1] u = true
  right : add2.gives [A 7 2,A 7 3] v = true
  packed : add2.gives [u,v] t = true
  scalar : G .add [bits t 0 32,bits t 32 32] w

variable {z : Option Nat} {p : Nat → Nat} {A : Nat → Nat → Nat} {u v t w i k : Nat}

private theorem snoc {x y z a : Nat} {xs : List Nat} (l : Adds x xs y) (g : G .add [y,a] z) :
    Adds x (xs ++ [a]) z := by
  induction l with
  | nil => exact .cons g .nil
  | cons h _ ih => exact .cons h (ih g)

theorem Strands.summed (h : Strands z p A u v t w) (bound : ∀ j < 64, p j < 2^32) :
    Summed z p w := by
  let end_ := fun a => bits (A 7 (a/2)) (32*(a%2)) 32
  refine ⟨end_,_,_,_,_,_,_,?_,two h.left (by decide : 0 < 2),two h.right (by decide : 0 < 2),
    two h.left (by decide : 1 < 2),two h.right (by decide : 1 < 2),
    two h.packed (by decide : 0 < 2),two h.packed (by decide : 1 < 2),h.scalar⟩
  intro a ha
  obtain ⟨k,i,hk,hi,rfl⟩ : ∃ k i, k < 4 ∧ i < 2 ∧ a = 2*k+i :=
    ⟨a/2,a%2,by omega,by omega,by omega⟩
  have running (j : Nat) (hj : j ≤ 7) : Adds (bits (A 0 k) (32*i) 32)
      ((List.range j).map fun r => p (8*(r+1)+(2*k+i))) (bits (A j k) (32*i) 32) := by
    induction j with
    | zero => exact .nil
    | succ j ih =>
      rw [List.range_succ,List.map_append,List.map_singleton]
      refine snoc (ih (by omega)) ?_
      obtain ⟨y,pack,add⟩ := h.next j hj k hk
      have step := two add hi
      obtain ⟨a,b⟩ := pack_parts pack
      rw [Nat.mod_eq_of_lt (bound (8*(j+1)+2*k) (by omega))] at a
      rw [Nat.mod_eq_of_lt (bound (8*(j+1)+2*k+1) (by omega))] at b
      simp only [List.map_cons,List.map_nil] at step
      rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
      · rw [Nat.mul_zero,a] at step
        exact step
      rw [Nat.mul_one,b] at step
      rw [Nat.mul_one,←Nat.add_assoc]
      exact step
  have seed := h.start k hk i hi
  have chain := running 7 le_rfl
  rw [show bits (A 7 k) (32*i) 32 = end_ (2*k+i) by
    unfold end_; rw [show (2*k+i)/2=k by omega,show (2*k+i)%2=i by omega]] at chain
  cases z with
  | none => rw [show bits (A 0 k) (32*i) 32 = p (2*k+i) from seed] at chain; exact chain
  | some v =>
    rcases (show 2*k+i = 0 ∨ 2*k+i = 1 ∨ 2 ≤ 2*k+i by omega) with zero|one|late
    · rw [zero] at seed chain ⊢
      exact .cons seed chain
    · rw [one] at seed chain ⊢
      exact .cons seed chain
    obtain ⟨m,eq⟩ : ∃ m, 2*k+i = m+2 := ⟨2*k+i-2,by omega⟩
    rw [eq] at seed chain ⊢
    rw [show bits (A 0 k) (32*i) 32 = p (m+2) from seed] at chain
    exact chain

end Lachesis.FA4SplitContext.Partial
