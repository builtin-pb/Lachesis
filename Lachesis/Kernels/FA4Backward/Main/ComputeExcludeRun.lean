import Kernels.FA4Backward.Main.ComputeExcludeAfter
import Kernels.FA4Backward.Main.ComputeRun
import Kernels.FA4Backward.Main.FinalExclude

/-! # Barrier five is confined to entry and exit of the compute role -/

namespace Lachesis.Backward.Main.Compute
open Front Setup Script Handle

variable {S : Launches} {D : Setup S} {t : S.Thread} {i : Nat}

theorem probabilities_basic : ∀ a ∈ probabilities D t i, Basic D t a := by
  unfold probabilities notify
  exact append_basic (append_basic (append_basic
    (append_basic a1723_basic a1735_basic) a1769_basic) probActs_basic)
    (append_basic (append_basic a2358_basic (signalPair_basic (by decide)))
      (releaseRow_basic (by decide)))

theorem lowActs_basic : ∀ a ∈ lowActs t i, Basic D t a := by
  unfold lowActs
  exact append_basic (append_basic
    (append_basic a2375_basic a2392_basic) Stats.actions_basic) a2500_basic

theorem highActs_basic : ∀ a ∈ highActs t i, Basic D t a := by
  unfold highActs
  exact append_basic (append_basic (append_basic (append_basic
    (append_basic a2544_basic Stats.actions_basic) a2652_basic) reuse_basic) a2505_basic) a2654_basic

theorem iteration_basic : ∀ a ∈ iteration D t i, Basic D t a := by
  unfold iteration returned send
  exact append_basic (append_basic (append_basic (append_basic
    (append_basic probabilities_basic lowActs_basic) highActs_basic)
    (append_basic a2697_basic (signalPair_basic (by decide))))
    (writes_basic (by decide))) (append_basic a2735_basic a2740_basic)

theorem iterations_basic {k : Nat} : ∀ a ∈ iterations D t i k, Basic D t a := by
  intro a ha
  unfold iterations at ha
  obtain ⟨j,_,hit⟩ := List.mem_flatMap.mp ha
  exact iteration_basic (i:=j) a hit

/-- Actions strictly between the initial sync and the final arrival. -/
def between (D : Setup S) (t : S.Thread) :=
  (before t).tail ++ (iterations D t 0 (work D t) ++ Final.middle D t)

theorem program_eq (D : Setup S) (t : S.Thread) :
    program D t = .barrier t 1614 5 416 true ::
      (between D t ++ [.barrier t 2876 5 416 false,Main.fixed exitRecord]) := by
  simp only [program,between,Final.program_eq,List.append_assoc,before,
    List.tail_cons,List.cons_append,List.nil_append]

end Lachesis.Backward.Main.Compute
#print axioms Lachesis.Backward.Main.Compute.program_eq
#print axioms Lachesis.Backward.Main.Compute.iterations_basic
