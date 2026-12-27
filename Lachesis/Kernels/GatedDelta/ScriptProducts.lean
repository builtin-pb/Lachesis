import Kernels.GatedDelta.SpellInverse
import Kernels.GatedDelta.SpellSteps
import Kernels.GatedDelta.First
import Kernels.GatedDelta.Second

/-! # Warps 8 and 10 spell their script -/

namespace Lachesis.GatedDelta
open Front Flow
variable {k : KLaunch} {d : KDecoded} {t : Thread k}

/-- A loop whose meetings carry no label. -/
theorem Tree.Spells.loop' {f : Nat → Tree → Tree} {q : Tree} {ln : Nat → List Line} {S : List Line} {N : Nat}
    (step : ∀ i < N, ∀ q S, Spells t [] S q → Spells t [] (ln i ++ S) (f i q)) (last : Spells t [] S q) :
    Spells t [] ((List.range N).flatMap ln ++ S) ((List.range N).foldr f q) := by
  induction N generalizing q S with
  | zero => exact last
  | succ N ih =>
    rw [List.range_succ,List.foldr_append,List.flatMap_append,List.append_assoc]
    refine ih (fun i hi => step i (Nat.lt_succ_of_lt hi)) ?_
    simpa using step N (Nat.lt_succ_self N) _ _ last

/-- The bar behind which Tensor Memory is there. -/
def opened : Line := (0,0,⟨0,.bar .alloc,[]⟩)

namespace First

def block (e : Bool) : List Cue := Step.cues e 1 pair

set_option maxRecDepth 16384 in
theorem right_ : pair.all (fun s => s.act.right_ 2) = true := by decide +kernel

def script (t : Thread k) : List Line :=
  opened :: (((List.range (tasks k t.1)).flatMap fun i => (List.range (chunks k t.1 i / 2)).flatMap fun a => (block (decide (elected t))).map fun c => (i,prior k t.1 i + 2*a,c)) ++
    [(tasks k t.1,prior k t.1 (tasks k t.1),⟨1,.wait .kk true 1,[]⟩)])

theorem spells : Tree.Spells t [] (script t) (tree t) := by
  refine .parameter (.bars (by simp) (.handle (.parameter ?_)))
  refine .loop' (fun i _ q S sub => .bounds (.loop' (fun a _ q S sub => .steps (g := 2) (by have := prior_even k t.1 i; omega) sub right_ 1) sub)) ?_
  exact .meet (by simp) (by simp) fun _ _ => .wait .quit

end First

namespace Second

def block (e : Bool) : List Cue := Step.cues e 1 (outputs ++ update)

set_option maxRecDepth 16384 in
theorem right_ : (outputs ++ update).all (fun s => s.act.right_ 1) = true := by decide +kernel

def script (t : Thread k) : List Line :=
  opened :: (((List.range (tasks k t.1)).flatMap fun i => (List.range (chunks k t.1 i)).flatMap fun a => (block (decide (elected t))).map fun c => (i,prior k t.1 i + a,c)) ++
    ([⟨1,.wait .ks true 0,[]⟩,⟨2,.wait .qs true 0,[]⟩,⟨3,.wait .state true 0,[]⟩] : List Cue).map fun c => (tasks k t.1,prior k t.1 (tasks k t.1),c))

theorem spells : Tree.Spells t [] (script t) (tree t) := by
  refine .parameter (.bars (by simp) (.handle (.parameter ?_)))
  refine .loop' (fun i _ q S sub => .bounds (.loop' (fun a _ q S sub => .steps (g := 1) (Nat.mod_one _) sub right_ 1) sub)) ?_
  exact .meet (by simp) (by simp) fun _ _ => .wait (.wait (.wait .quit))

end Second
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.First.spells
#print axioms Lachesis.GatedDelta.Second.spells
