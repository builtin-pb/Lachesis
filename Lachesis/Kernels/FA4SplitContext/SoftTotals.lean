import Kernels.FA4SplitContext.SoftKeep
import Kernels.FA4SplitContext.PartialSchedule

/-! # Both reductions over the actual registers of the softmax lane -/

namespace Lachesis.FA4SplitContext.Soft
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
open Front Flow Prepare Partial Partial.Read
open FA4Causal (G fr)
open FA4Causal.V (G_lt)
open Corr.Fix (Block)
open Lachesis.Float (f32)

noncomputable def probs (pc : Nat) := (List.range 64).map (P pc)
noncomputable def packed (pc : Nat) := (List.range 16).map (quad pc) ++ probs pc

private theorem replace_values {f g : Nat → Nat} {z : Option Nat} {w : Nat}
    (sum : Summed z f w) (eq : ∀ r < 64, f r = g r) : Summed z g w := by
  obtain ⟨a,b,c,d,u,v,t,h,tail⟩ := sum
  refine ⟨a,b,c,d,u,v,t,?_,tail⟩
  intro r hr
  have chain := h r hr
  have head (i : Nat) (hi : i < 2) :
      (List.range 8).map (fun j => f (8*j+i)) = (List.range 8).map (fun j => g (8*j+i)) :=
    List.map_congr_left fun j hj => eq _ (by have := List.mem_range.mp hj; omega)
  have other (i : Nat) (hi : i < 8) :
      (List.range 7).map (fun j => f (8*(j+1)+i)) =
        (List.range 7).map (fun j => g (8*(j+1)+i)) :=
    List.map_congr_left fun j hj => eq _ (by have := List.mem_range.mp hj; omega)
  cases z with
  | none =>
    simp only at chain ⊢
    rwa [eq r (by omega),other r hr] at chain
  | some v =>
    rcases (by omega : r=0 ∨ r=1 ∨ 2≤r) with rfl|rfl|big
    · have same := head 0 (by decide)
      simp only [Nat.add_zero] at same
      simp only at chain ⊢
      rwa [same] at chain
    · simp only at chain ⊢
      rwa [head 1 (by decide)] at chain
    obtain ⟨j,rfl⟩ : ∃ j,r=j+2 := ⟨r-2,by omega⟩
    simp only at chain ⊢
    rwa [eq (j+2) (by omega),other (j+2) hr] at chain

variable {c : FA4SplitContext.Call} {B : Block c} {tid i k j top prev factor : Nat}
  {L : Type} {e : Env Reg L} {n m : Nat} {tail : List (Entry L)} {f : Nat → Nat}
  (text : OfText e forward.line 5309 0)
include text

theorem first_sum (fit : ∀ j < 64, f (P 2749 j) < 2^32)
    (next : ∀ w, Summed none (fun j => f (P 2749 j)) w → w < 2^32 →
      Walk e n 2959 m ((2538,w)::(2185,top)::first B tid i k) tail) :
    Walk e (n+65) 2894 m (fr (probs 2749) f ++ (2185,top)::first B tid i k) tail := by
  refine segment (n:=n+1) text 64 (probs 2749 ++ 2185::firstKeys) [2536,2537] rfl
    (by decide +kernel) fun g facts known => ?_
  have eq := reflect (f:=f) known 0 (probs 2749) [] 64 (P 2749) rfl rfl (by decide +kernel)
  have bound : ∀ j < 64, g (P 2749 j) < 2^32 := fun j hj => (eq j hj).trans_lt (fit j hj)
  refine Go.any (ns:=[g 2536,g 2537]) text rfl rfl rfl rfl
    (AluOp.gives_total (.flt .add f32 1 .rn false false) (by decide) _) fun w add => ?_
  have sum := initial_sum facts first_adds bound add
  have computed : Summed none (fun j => f (P 2749 j)) w := replace_values sum eq
  refine Go.sel ?_ (next w computed (G_lt add))
  repeat' first | exact True.intro | refine And.intro rfl ?_

theorem later_sum (fit : ∀ j < 64, f (P 3086 j) < 2^32)
    (next : ∀ w, (∃ y, G .mul [prev,factor] y ∧ Summed (some y) (fun j => f (P 3086 j)) w) →
      w < 2^32 → Walk e n 3299 m ((2538,w)::(2185,top)::rest B tid i k j) tail) :
    Walk e (n+69) 3230 m (fr (probs 3086) f ++
      (2652,factor)::(2538,prev)::(2185,top)::rest B tid i k j) tail := by
  refine segment (n:=n+1) text 68 (probs 3086 ++ 2652::2538::2185::restKeys) [2972,2973] rfl
    (by decide +kernel) fun g facts known => ?_
  have eq := reflect (f:=f) known 0 (probs 3086) [] 64 (P 3086) rfl rfl (by decide +kernel)
  have bound : ∀ j < 64, g (P 3086 j) < 2^32 := fun j hj => (eq j hj).trans_lt (fit j hj)
  refine Go.any (ns:=[g 2972,g 2973]) text rfl rfl rfl rfl
    (AluOp.gives_total (.flt .add f32 1 .rn false false) (by decide) _) fun w add => ?_
  obtain ⟨y,mul,sum⟩ := following_sum facts next_adds bound add
  rw [known 2538 prev rfl,known 2652 factor rfl] at mul
  refine Go.sel ?_ (next w ⟨y,mul,?_⟩ (G_lt add))
  · repeat' first | exact True.intro | refine And.intro rfl ?_
  exact replace_values sum eq

end Lachesis.FA4SplitContext.Soft
