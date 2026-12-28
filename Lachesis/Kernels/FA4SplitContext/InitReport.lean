import Kernels.FA4SplitContext.InitLaunch
import Kernels.FA4SplitContext.W15Path
import Kernels.FA4SplitContext.W15Args

/-! # Meeting ordinals through PC 177

There are 16 elections, two CTA synchronizations and the three leading
broadcasts in warp zero. Other warps make the same broadcasts and reach
the same two CTA barriers, without the elections. -/
namespace Lachesis.FA4SplitContext.Tile
open Front Flow Prepare W15
open Dispatch (Location)

def setupTable (w : Nat) : Table where
  site i :=
    if i < 3 then [26,29,30][i]?.getD 0
    else if w = 0 then
      [50,59,65,76,84,94,100,109,115,123,129,139,145,153,161,163,171,177][i-3]?.getD 0
    else if i = 3 then 161 else 177
  value i _ := if i = 0 then 1024 else if i < 3 then w else 0

def setupCount (w : Nat) := if w = 0 then 21 else 5

variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {m pc : Nat} {K : Table}

private theorem fresh_role (H : History c S p f a) {ls : List Location} {v : MbCount} :
    Role H t K m (fresh pc ls v) := by
  refine .plain rfl ?_ (fun _ _ _ _ _ _ => trivial)
  rintro _ rfl
  simp

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4600000 in
private theorem leading (H : History c S p f a) (B : Nat → Nat → List Location) (winner : Fin 32) :
    Script H t (setupTable 0) 21 3 (initWork (S.prog.env t) B winner) := by
  by_cases wins : winner = (S.prog.env t).lane
  all_goals
    simp only [initWork,stageInputs,stageOutputs,stageCorrections,stageMail,wins,if_true,
      if_false,List.cons_append,List.nil_append]
    repeat' first
      | exact Script.nil
      | refine Script.step (fresh_role H) ?_
      | refine Script.step (W15.fence H) ?_
      | refine Script.step (.shfl rfl rfl) ?_
      | refine Script.step (.bar rfl rfl) ?_

theorem setup_script (H : History c S p f a) (ht : t.1.val = 1) (w : Nat) :
    Script H t (setupTable w) (setupCount w) 0 (startup c f t w) := by
  have A : Script H t (setupTable w) 3 0 (firstSteps c t w) := by
    rw [firstSteps,← List.cons_append]
    exact (W15.start H ht).append
      (.step (.shfl rfl rfl) (.step (.shfl rfl rfl) (.step (.shfl rfl rfl) .nil)))
  refine A.append ?_
  by_cases h : w = 0
  · subst w
    exact leading H _ _
  · simp only [h,setupCount,if_false]
    refine .step (W15.fence H) (.step (.bar ?_ rfl) (.step (W15.fence H) (.step (.bar ?_ rfl) .nil)))
    · change (setupTable w).site 3 = 161
      simp [setupTable,h]
    · change (setupTable w).site 4 = 177
      simp [setupTable,h]

#print axioms setup_script
end Lachesis.FA4SplitContext.Tile
