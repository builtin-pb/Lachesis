import Kernels.FA4SplitContext.InitPrefetch

/-! # Elected creation of synchronization objects in warp zero -/

namespace Lachesis.FA4SplitContext.Tile
open Front Flow Prepare

variable {L : Type} {e : Env Reg L} {n m tid x : Nat} {c : FA4SplitContext.Call}
  {B : Nat → Nat → List L} {winner : Fin 32} {tail : List (Entry L)}
  (text : OfText e forward.line 5309 0) (area : SetupArea e B)
  (pick : e.elected full = some winner) (peers : e.peers full = 32)

def stageInputs (e : Env Reg L) (B : Nat → Nat → List L) (won : Prop) [Decidable won] : List (Entry L) :=
  exchange e 50 (fun _ => 0) ::
  ((if won then [fresh 54 (B 0 8) ⟨1,by decide⟩, fresh 55 (B 8 8) ⟨1,by decide⟩] else []) ++
  exchange e 59 (fun _ => 0) ::
  ((if won then [fresh 63 (B 16 8) ⟨1,by decide⟩, fresh 64 (B 24 8) ⟨1,by decide⟩] else []) ++
  exchange e 65 (fun _ => 0) ::
  ((if won then [fresh 69 (B 32 8) ⟨1,by decide⟩, fresh 70 (B 40 8) ⟨1,by decide⟩, fresh 71 (B 48 8) ⟨1,by decide⟩, fresh 72 (B 56 8) ⟨1,by decide⟩] else []) ++
  exchange e 76 (fun _ => 0) ::
  ((if won then [fresh 80 (B 64 8) ⟨1,by decide⟩, fresh 81 (B 72 8) ⟨1,by decide⟩, fresh 82 (B 80 8) ⟨1,by decide⟩, fresh 83 (B 88 8) ⟨1,by decide⟩] else []) ++
  exchange e 84 (fun _ => 0) ::
  ((if won then [fresh 88 (B 96 8) ⟨1,by decide⟩, fresh 89 (B 104 8) ⟨1,by decide⟩] else []) ++
  [])))))

include text area pick in
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 16384 in
theorem stageInputs_path (next : Walk e n 90 (m+5) (baseRegs c tid x 0) tail) :
    Walk e (n+42) 48 m (baseRegs c tid x 0) (stageInputs e B (winner = e.lane) ++ tail) := by
  by_cases wins : winner = e.lane
  · simp only [stageInputs,if_pos wins,List.nil_append,List.cons_append,List.append_assoc]
    refine Go.alu (pc:=48) text rfl rfl rfl rfl rfl rfl ?_
    refine Go.past (pc:=49) text rfl rfl rfl rfl ?_
    refine elect (pc:=50) text rfl rfl pick ?_
    refine Go.alu (pc:=51) text rfl rfl rfl rfl rfl ind_not ?_
    refine Go.past (pc:=52) (w:=ind (winner ≠ e.lane)) text rfl rfl rfl (ind_zero (not_not.mpr wins)) ?_
    refine Go.alu (pc:=53) text rfl rfl rfl rfl rfl rfl ?_
    refine init_word (pc:=54) (x:=0) text area rfl rfl rfl (by decide) rfl rfl rfl ?_
    refine init_word (pc:=55) (x:=8) text area rfl rfl rfl (by decide) rfl rfl rfl ?_
    refine Go.alu (pc:=56) text rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu (pc:=57) text rfl rfl rfl rfl rfl rfl ?_
    refine Go.past (pc:=58) text rfl rfl rfl rfl ?_
    refine elect (pc:=59) text rfl rfl pick ?_
    refine Go.alu (pc:=60) text rfl rfl rfl rfl rfl ind_not ?_
    refine Go.past (pc:=61) (w:=ind (winner ≠ e.lane)) text rfl rfl rfl (ind_zero (not_not.mpr wins)) ?_
    refine Go.alu (pc:=62) text rfl rfl rfl rfl rfl rfl ?_
    refine init_word (pc:=63) (x:=16) text area rfl rfl rfl (by decide) rfl rfl rfl ?_
    refine init_word (pc:=64) (x:=24) text area rfl rfl rfl (by decide) rfl rfl rfl ?_
    refine elect (pc:=65) text rfl rfl pick ?_
    refine Go.alu (pc:=66) text rfl rfl rfl rfl rfl ind_not ?_
    refine Go.past (pc:=67) (w:=ind (winner ≠ e.lane)) text rfl rfl rfl (ind_zero (not_not.mpr wins)) ?_
    refine Go.alu (pc:=68) text rfl rfl rfl rfl rfl rfl ?_
    refine init_word (pc:=69) (x:=32) text area rfl rfl rfl (by decide) rfl rfl rfl ?_
    refine init_word (pc:=70) (x:=40) text area rfl rfl rfl (by decide) rfl rfl rfl ?_
    refine init_word (pc:=71) (x:=48) text area rfl rfl rfl (by decide) rfl rfl rfl ?_
    refine init_word (pc:=72) (x:=56) text area rfl rfl rfl (by decide) rfl rfl rfl ?_
    refine Go.alu (pc:=73) text rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu (pc:=74) text rfl rfl rfl rfl rfl rfl ?_
    refine Go.past (pc:=75) text rfl rfl rfl rfl ?_
    refine elect (pc:=76) text rfl rfl pick ?_
    refine Go.alu (pc:=77) text rfl rfl rfl rfl rfl ind_not ?_
    refine Go.past (pc:=78) (w:=ind (winner ≠ e.lane)) text rfl rfl rfl (ind_zero (not_not.mpr wins)) ?_
    refine Go.alu (pc:=79) text rfl rfl rfl rfl rfl rfl ?_
    refine init_word (pc:=80) (x:=64) text area rfl rfl rfl (by decide) rfl rfl rfl ?_
    refine init_word (pc:=81) (x:=72) text area rfl rfl rfl (by decide) rfl rfl rfl ?_
    refine init_word (pc:=82) (x:=80) text area rfl rfl rfl (by decide) rfl rfl rfl ?_
    refine init_word (pc:=83) (x:=88) text area rfl rfl rfl (by decide) rfl rfl rfl ?_
    refine elect (pc:=84) text rfl rfl pick ?_
    refine Go.alu (pc:=85) text rfl rfl rfl rfl rfl ind_not ?_
    refine Go.past (pc:=86) (w:=ind (winner ≠ e.lane)) text rfl rfl rfl (ind_zero (not_not.mpr wins)) ?_
    refine Go.alu (pc:=87) text rfl rfl rfl rfl rfl rfl ?_
    refine init_word (pc:=88) (x:=96) text area rfl rfl rfl (by decide) rfl rfl rfl ?_
    refine init_word (pc:=89) (x:=104) text area rfl rfl rfl (by decide) rfl rfl rfl ?_
    refine Go.sel ?_ next
    repeat' first | exact True.intro | refine And.intro rfl ?_
  · simp only [stageInputs,if_neg wins,List.nil_append,List.cons_append,List.append_assoc]
    refine Go.alu (pc:=48) text rfl rfl rfl rfl rfl rfl ?_
    refine Go.past (pc:=49) text rfl rfl rfl rfl ?_
    refine elect (pc:=50) text rfl rfl pick ?_
    refine Go.alu (pc:=51) text rfl rfl rfl rfl rfl ind_not ?_
    refine Go.taken (pc:=52) (w:=ind (winner ≠ e.lane)) text rfl rfl rfl (ind_ne.mpr wins) ?_
    refine Go.alu (pc:=56) text rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu (pc:=57) text rfl rfl rfl rfl rfl rfl ?_
    refine Go.past (pc:=58) text rfl rfl rfl rfl ?_
    refine elect (pc:=59) text rfl rfl pick ?_
    refine Go.alu (pc:=60) text rfl rfl rfl rfl rfl ind_not ?_
    refine Go.taken (pc:=61) (w:=ind (winner ≠ e.lane)) text rfl rfl rfl (ind_ne.mpr wins) ?_
    refine elect (pc:=65) text rfl rfl pick ?_
    refine Go.alu (pc:=66) text rfl rfl rfl rfl rfl ind_not ?_
    refine Go.taken (pc:=67) (w:=ind (winner ≠ e.lane)) text rfl rfl rfl (ind_ne.mpr wins) ?_
    refine Go.alu (pc:=73) text rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu (pc:=74) text rfl rfl rfl rfl rfl rfl ?_
    refine Go.past (pc:=75) text rfl rfl rfl rfl ?_
    refine elect (pc:=76) text rfl rfl pick ?_
    refine Go.alu (pc:=77) text rfl rfl rfl rfl rfl ind_not ?_
    refine Go.taken (pc:=78) (w:=ind (winner ≠ e.lane)) text rfl rfl rfl (ind_ne.mpr wins) ?_
    refine elect (pc:=84) text rfl rfl pick ?_
    refine Go.alu (pc:=85) text rfl rfl rfl rfl rfl ind_not ?_
    refine Go.taken (pc:=86) (w:=ind (winner ≠ e.lane)) text rfl rfl rfl (ind_ne.mpr wins) ?_
    refine Go.sel ?_ (Go.mono next (by omega))
    repeat' first | exact True.intro | refine And.intro rfl ?_

#print axioms stageInputs_path
end Lachesis.FA4SplitContext.Tile
