import Kernels.FA4SplitContext.InitLaunch

/-! # From the last initialization barrier to register adjustment -/
namespace Lachesis.FA4SplitContext.Tile.Start
open Front Flow Prepare
open Dispatch (Location)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1600000 in
theorem adjustment (H : History c S p f a) (ht : t.1.val=1) (upper : 12 ≤ t.2.2.val/32) :
    Sim (S.prog.env t) (fun _ _ => True) (script (S.prog.env t)) 73
      (S.prog.env t).start (startup c f t (t.2.2.val/32) ++
        [adjust (S.prog.env t) 180 (some 1,.wg t.2.1.val (t.2.2.val/128)),
          {cutoff with pc := 181}]) := by
  have lim : t.2.2.val/32 < 16 := by have := (limits H ht).2; omega
  have code := text H ht
  simp only [startup,firstSteps,if_neg (by omega : t.2.2.val/32 ≠ 0),
    List.cons_append,List.append_assoc]
  refine startAfter H ht ?_
  refine load_args H ht ?_
  refine identify code rfl lim ?_
  refine other_init code (units H ht).1 (by omega) lim ?_
  refine Go.alu (pc:=178) (w:=0) code rfl rfl rfl rfl rfl ?_ ?_
  · generalize t.2.2.val/32 = w at upper lim ⊢
    interval_cases w <;> rfl
  refine Go.past (pc:=179) code rfl rfl rfl rfl ?_
  refine setmax (pc:=180) code rfl rfl (units H ht).2.2 ?_
  refine act code rfl rfl (fun s hs => ?_) ?_
  · exact alu_can code hs rfl rfl ((gives_apply rfl).mpr rfl)
  rintro s out z hs h
  have h' := alu_did code hs rfl rfl h
  exact ⟨h'.1,nofun⟩

end Lachesis.FA4SplitContext.Tile.Start
#print axioms Lachesis.FA4SplitContext.Tile.Start.adjustment
