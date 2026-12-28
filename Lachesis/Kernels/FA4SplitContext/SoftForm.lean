import Kernels.FA4SplitContext.SoftTotals
import Kernels.FA4SplitContext.PartialForm

/-! # Shift, exponential and packed conversion between arrival and tensor store -/

namespace Lachesis.FA4SplitContext.Soft
set_option maxRecDepth 16384
set_option maxHeartbeats 2800000
open Front Flow Prepare Partial Partial.Read
open FA4Causal (G fr Weighs Shifted)
open FA4Causal.V (Twice halfOf cellOf)
open Corr.Fix (Block)

def factor := 0x3e47c895
noncomputable def maskedKeys := (List.range 64).map (masked 2418)
noncomputable def pairKeys := (List.range 32).map pairNext

def formed (s shift : Nat) (x : Nat → Nat) (pc : Nat) (f : Nat → Nat) : Prop :=
  ∀ i < 64, Weighs s shift (x i) (f (P pc i)) (halfOf (cellOf fun j => f (quad pc j)) i)

theorem formed.fit {s shift : Nat} {x : Nat → Nat} {pc : Nat} {f : Nat → Nat}
    (done : formed s shift x pc f) : ∀ i < 64, f (P pc i) < 2^32 := by
  intro i hi
  obtain ⟨_,_,a,_⟩ := done i hi
  exact a.1

variable {c : FA4SplitContext.Call} {B : Block c} {tid i k j top prev α ref : Nat}
  {L : Type} {e : Env Reg L} {n m : Nat} {tail : List (Entry L)} {f x : Nat → Nat}
  (text : OfText e forward.line 5309 0)

private theorem duplicated : Twice (Corr.Fix.pair factor factor) factor :=
  dup (by decide) ((gives_apply rfl).mpr rfl)

include text

theorem first_form_walk (eq : ∀ i < 64, f (masked 2418 i) = x i) (fit : ∀ i < 64, x i < 2^32)
    (next : ∀ g shift, Shifted factor ref shift → formed factor shift x 2749 g →
      Walk e n 2861 m (fr (packed 2749) g ++ (2185,top)::first B tid i k) tail) :
    Walk e (n+212) 2649 m (fr maskedKeys f ++ (2187,ref)::(2185,top)::first B tid i k) tail := by
  refine segment text 212 (maskedKeys ++ 2187::2185::firstKeys) (packed 2749) rfl
    (by decide +kernel) fun g facts known => ?_
  have matchX := reflect (f:=f) known 0 maskedKeys [] 64 (masked 2418) rfl rfl (by decide +kernel)
  have words (i : Nat) (hi : i < 64) := (matchX i hi).trans (eq i hi)
  have sc := known 1834 factor rfl
  have pair := known 1846 (Corr.Fix.pair factor factor) rfl
  have center := known 2187 ref rfl
  obtain ⟨shift,values⟩ := first_form facts (by rw [pair,sc]; exact duplicated)
    (fun i hi => (words i hi).trans_lt (fit i hi))
  rw [sc,center] at shift
  rw [sc] at values
  have got : formed factor (g 2190) x 2749 g := by
    intro i hi
    rw [←words i hi]
    exact values i hi
  refine trim (f:=g) 0 (packed 2749) (packed 2749) [] rfl rfl
    (by simp [List.all_eq_true]) ?_ (next g _ shift got)
  repeat' first | exact True.intro | refine And.intro rfl ?_

theorem next_form_walk (eq : ∀ i < 64, bits (f (pairNext (i/2))) (32*(i%2)) 32 = x i)
    (next : ∀ g shift, Shifted factor ref shift → formed factor shift x 3086 g →
      Walk e n 3198 m (fr (packed 3086) g ++
        (2652,α)::(2538,prev)::(2185,top)::rest B tid i k j) tail) :
    Walk e (n+180) 3018 m (fr pairKeys f ++ (2651,ref)::
        (2652,α)::(2538,prev)::(2185,top)::rest B tid i k j) tail := by
  refine segment text 180 (pairKeys ++ 2651::2652::2538::2185::restKeys) (packed 3086) rfl
    (by decide +kernel) fun g facts known => ?_
  have vals := reflect (f:=f) known 0 pairKeys [] 32 pairNext rfl rfl (by decide +kernel)
  have sc := known 1834 factor rfl
  have pair := known 1846 (Corr.Fix.pair factor factor) rfl
  have center := known 2651 ref rfl
  obtain ⟨shift,values⟩ := next_form (x:=x) facts (by rw [pair,sc]; exact duplicated)
    (fun i hi => by rw [vals _ (by omega)]; exact eq i hi)
  rw [sc,center] at shift
  rw [sc] at values
  refine trim (f:=g) 0 (packed 3086) (packed 3086) [] rfl rfl
    (by simp [List.all_eq_true]) ?_ (next g _ shift values)
  repeat' first | exact True.intro | refine And.intro rfl ?_

end Lachesis.FA4SplitContext.Soft
