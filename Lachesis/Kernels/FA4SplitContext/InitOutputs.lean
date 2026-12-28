import Kernels.FA4SplitContext.InitPrefetch

/-! # Elected creation of synchronization objects in warp zero -/

namespace Lachesis.FA4SplitContext.Tile
open Front Flow Prepare

variable {L : Type} {e : Env Reg L} {n m tid x : Nat} {c : FA4SplitContext.Call}
  {B : Nat → Nat → List L} {winner : Fin 32} {tail : List (Entry L)}
  (text : OfText e forward.line 5309 0) (area : SetupArea e B)
  (pick : e.elected full = some winner) (peers : e.peers full = 32)

def stageOutputs (e : Env Reg L) (B : Nat → Nat → List L) (won : Prop) [Decidable won] : List (Entry L) :=
  exchange e 94 (fun _ => 0) ::
  ((if won then [fresh 98 (B 112 8) ⟨256,by decide⟩, fresh 99 (B 120 8) ⟨256,by decide⟩] else []) ++
  exchange e 100 (fun _ => 0) ::
  ((if won then [fresh 104 (B 128 8) ⟨4,by decide⟩, fresh 105 (B 136 8) ⟨4,by decide⟩] else []) ++
  exchange e 109 (fun _ => 0) ::
  ((if won then [fresh 113 (B 144 8) ⟨1,by decide⟩, fresh 114 (B 152 8) ⟨1,by decide⟩] else []) ++
  exchange e 115 (fun _ => 0) ::
  ((if won then [fresh 119 (B 160 8) ⟨1,by decide⟩, fresh 120 (B 168 8) ⟨1,by decide⟩] else []) ++
  exchange e 123 (fun _ => 0) ::
  ((if won then [fresh 127 (B 176 8) ⟨128,by decide⟩, fresh 128 (B 184 8) ⟨128,by decide⟩] else []) ++
  exchange e 129 (fun _ => 0) ::
  ((if won then [fresh 133 (B 192 8) ⟨128,by decide⟩, fresh 134 (B 200 8) ⟨128,by decide⟩] else []) ++
  []))))))

include text area pick in
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 16384 in
theorem stageOutputs_path (next : Walk e n 135 (m+6) (baseRegs c tid x 0) tail) :
    Walk e (n+45) 90 m (baseRegs c tid x 0) (stageOutputs e B (winner = e.lane) ++ tail) := by
  by_cases wins : winner = e.lane
  · simp only [stageOutputs,if_pos wins,List.nil_append,List.cons_append,List.append_assoc]
    refine Go.alu (pc:=90) text rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu (pc:=91) text rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu (pc:=92) text rfl rfl rfl rfl rfl rfl ?_
    refine Go.past (pc:=93) text rfl rfl rfl rfl ?_
    refine elect (pc:=94) text rfl rfl pick ?_
    refine Go.alu (pc:=95) text rfl rfl rfl rfl rfl ind_not ?_
    refine Go.past (pc:=96) (w:=ind (winner ≠ e.lane)) text rfl rfl rfl (ind_zero (not_not.mpr wins)) ?_
    refine Go.alu (pc:=97) text rfl rfl rfl rfl rfl rfl ?_
    refine init_word (pc:=98) (x:=112) text area rfl rfl rfl (by decide) rfl rfl rfl ?_
    refine init_word (pc:=99) (x:=120) text area rfl rfl rfl (by decide) rfl rfl rfl ?_
    refine elect (pc:=100) text rfl rfl pick ?_
    refine Go.alu (pc:=101) text rfl rfl rfl rfl rfl ind_not ?_
    refine Go.past (pc:=102) (w:=ind (winner ≠ e.lane)) text rfl rfl rfl (ind_zero (not_not.mpr wins)) ?_
    refine Go.alu (pc:=103) text rfl rfl rfl rfl rfl rfl ?_
    refine init_word (pc:=104) (x:=128) text area rfl rfl rfl (by decide) rfl rfl rfl ?_
    refine init_word (pc:=105) (x:=136) text area rfl rfl rfl (by decide) rfl rfl rfl ?_
    refine Go.alu (pc:=106) text rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu (pc:=107) text rfl rfl rfl rfl rfl rfl ?_
    refine Go.past (pc:=108) text rfl rfl rfl rfl ?_
    refine elect (pc:=109) text rfl rfl pick ?_
    refine Go.alu (pc:=110) text rfl rfl rfl rfl rfl ind_not ?_
    refine Go.past (pc:=111) (w:=ind (winner ≠ e.lane)) text rfl rfl rfl (ind_zero (not_not.mpr wins)) ?_
    refine Go.alu (pc:=112) text rfl rfl rfl rfl rfl rfl ?_
    refine init_word (pc:=113) (x:=144) text area rfl rfl rfl (by decide) rfl rfl rfl ?_
    refine init_word (pc:=114) (x:=152) text area rfl rfl rfl (by decide) rfl rfl rfl ?_
    refine elect (pc:=115) text rfl rfl pick ?_
    refine Go.alu (pc:=116) text rfl rfl rfl rfl rfl ind_not ?_
    refine Go.past (pc:=117) (w:=ind (winner ≠ e.lane)) text rfl rfl rfl (ind_zero (not_not.mpr wins)) ?_
    refine Go.alu (pc:=118) text rfl rfl rfl rfl rfl rfl ?_
    refine init_word (pc:=119) (x:=160) text area rfl rfl rfl (by decide) rfl rfl rfl ?_
    refine init_word (pc:=120) (x:=168) text area rfl rfl rfl (by decide) rfl rfl rfl ?_
    refine Go.alu (pc:=121) text rfl rfl rfl rfl rfl rfl ?_
    refine Go.past (pc:=122) text rfl rfl rfl rfl ?_
    refine elect (pc:=123) text rfl rfl pick ?_
    refine Go.alu (pc:=124) text rfl rfl rfl rfl rfl ind_not ?_
    refine Go.past (pc:=125) (w:=ind (winner ≠ e.lane)) text rfl rfl rfl (ind_zero (not_not.mpr wins)) ?_
    refine Go.alu (pc:=126) text rfl rfl rfl rfl rfl rfl ?_
    refine init_word (pc:=127) (x:=176) text area rfl rfl rfl (by decide) rfl rfl rfl ?_
    refine init_word (pc:=128) (x:=184) text area rfl rfl rfl (by decide) rfl rfl rfl ?_
    refine elect (pc:=129) text rfl rfl pick ?_
    refine Go.alu (pc:=130) text rfl rfl rfl rfl rfl ind_not ?_
    refine Go.past (pc:=131) (w:=ind (winner ≠ e.lane)) text rfl rfl rfl (ind_zero (not_not.mpr wins)) ?_
    refine Go.alu (pc:=132) text rfl rfl rfl rfl rfl rfl ?_
    refine init_word (pc:=133) (x:=192) text area rfl rfl rfl (by decide) rfl rfl rfl ?_
    refine init_word (pc:=134) (x:=200) text area rfl rfl rfl (by decide) rfl rfl rfl ?_
    refine Go.sel ?_ next
    repeat' first | exact True.intro | refine And.intro rfl ?_
  · simp only [stageOutputs,if_neg wins,List.nil_append,List.cons_append,List.append_assoc]
    refine Go.alu (pc:=90) text rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu (pc:=91) text rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu (pc:=92) text rfl rfl rfl rfl rfl rfl ?_
    refine Go.past (pc:=93) text rfl rfl rfl rfl ?_
    refine elect (pc:=94) text rfl rfl pick ?_
    refine Go.alu (pc:=95) text rfl rfl rfl rfl rfl ind_not ?_
    refine Go.taken (pc:=96) (w:=ind (winner ≠ e.lane)) text rfl rfl rfl (ind_ne.mpr wins) ?_
    refine elect (pc:=100) text rfl rfl pick ?_
    refine Go.alu (pc:=101) text rfl rfl rfl rfl rfl ind_not ?_
    refine Go.taken (pc:=102) (w:=ind (winner ≠ e.lane)) text rfl rfl rfl (ind_ne.mpr wins) ?_
    refine Go.alu (pc:=106) text rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu (pc:=107) text rfl rfl rfl rfl rfl rfl ?_
    refine Go.past (pc:=108) text rfl rfl rfl rfl ?_
    refine elect (pc:=109) text rfl rfl pick ?_
    refine Go.alu (pc:=110) text rfl rfl rfl rfl rfl ind_not ?_
    refine Go.taken (pc:=111) (w:=ind (winner ≠ e.lane)) text rfl rfl rfl (ind_ne.mpr wins) ?_
    refine elect (pc:=115) text rfl rfl pick ?_
    refine Go.alu (pc:=116) text rfl rfl rfl rfl rfl ind_not ?_
    refine Go.taken (pc:=117) (w:=ind (winner ≠ e.lane)) text rfl rfl rfl (ind_ne.mpr wins) ?_
    refine Go.alu (pc:=121) text rfl rfl rfl rfl rfl rfl ?_
    refine Go.past (pc:=122) text rfl rfl rfl rfl ?_
    refine elect (pc:=123) text rfl rfl pick ?_
    refine Go.alu (pc:=124) text rfl rfl rfl rfl rfl ind_not ?_
    refine Go.taken (pc:=125) (w:=ind (winner ≠ e.lane)) text rfl rfl rfl (ind_ne.mpr wins) ?_
    refine elect (pc:=129) text rfl rfl pick ?_
    refine Go.alu (pc:=130) text rfl rfl rfl rfl rfl ind_not ?_
    refine Go.taken (pc:=131) (w:=ind (winner ≠ e.lane)) text rfl rfl rfl (ind_ne.mpr wins) ?_
    refine Go.sel ?_ (Go.mono next (by omega))
    repeat' first | exact True.intro | refine And.intro rfl ?_

#print axioms stageOutputs_path
end Lachesis.FA4SplitContext.Tile
