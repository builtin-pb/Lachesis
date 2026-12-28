import Kernels.FA4SplitContext.InitPrefetch

/-! # Elected creation of synchronization objects in warp zero -/

namespace Lachesis.FA4SplitContext.Tile
open Front Flow Prepare

variable {L : Type} {e : Env Reg L} {n m tid x : Nat} {c : FA4SplitContext.Call}
  {B : Nat → Nat → List L} {winner : Fin 32} {tail : List (Entry L)}
  (text : OfText e forward.line 5309 0) (area : SetupArea e B)
  (pick : e.elected full = some winner) (peers : e.peers full = 32)

def stageCorrections (e : Env Reg L) (B : Nat → Nat → List L) (won : Prop) [Decidable won] : List (Entry L) :=
  exchange e 139 (fun _ => 0) ::
  ((if won then [fresh 143 (B 208 8) ⟨128,by decide⟩, fresh 144 (B 216 8) ⟨128,by decide⟩] else []) ++
  exchange e 145 (fun _ => 0) ::
  ((if won then [fresh 149 (B 256 8) ⟨4,by decide⟩] else []) ++
  exchange e 153 (fun _ => 0) ::
  ((if won then [fresh 157 (B 264 8) ⟨1,by decide⟩] else []) ++
  [])))

include text area pick in
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 16384 in
theorem stageCorrections_path (next : Walk e n 158 (m+3) (baseRegs c tid x 0) tail) :
    Walk e (n+23) 135 m (baseRegs c tid x 0) (stageCorrections e B (winner = e.lane) ++ tail) := by
  by_cases wins : winner = e.lane
  · simp only [stageCorrections,if_pos wins,List.nil_append,List.cons_append,List.append_assoc]
    refine Go.alu (pc:=135) text rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu (pc:=136) text rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu (pc:=137) text rfl rfl rfl rfl rfl rfl ?_
    refine Go.past (pc:=138) text rfl rfl rfl rfl ?_
    refine elect (pc:=139) text rfl rfl pick ?_
    refine Go.alu (pc:=140) text rfl rfl rfl rfl rfl ind_not ?_
    refine Go.past (pc:=141) (w:=ind (winner ≠ e.lane)) text rfl rfl rfl (ind_zero (not_not.mpr wins)) ?_
    refine Go.alu (pc:=142) text rfl rfl rfl rfl rfl rfl ?_
    refine init_word (pc:=143) (x:=208) text area rfl rfl rfl (by decide) rfl rfl rfl ?_
    refine init_word (pc:=144) (x:=216) text area rfl rfl rfl (by decide) rfl rfl rfl ?_
    refine elect (pc:=145) text rfl rfl pick ?_
    refine Go.alu (pc:=146) text rfl rfl rfl rfl rfl ind_not ?_
    refine Go.past (pc:=147) (w:=ind (winner ≠ e.lane)) text rfl rfl rfl (ind_zero (not_not.mpr wins)) ?_
    refine Go.alu (pc:=148) text rfl rfl rfl rfl rfl rfl ?_
    refine init_word (pc:=149) (x:=256) text area rfl rfl rfl (by decide) rfl rfl rfl ?_
    refine Go.alu (pc:=150) text rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu (pc:=151) text rfl rfl rfl rfl rfl rfl ?_
    refine Go.past (pc:=152) text rfl rfl rfl rfl ?_
    refine elect (pc:=153) text rfl rfl pick ?_
    refine Go.alu (pc:=154) text rfl rfl rfl rfl rfl ind_not ?_
    refine Go.past (pc:=155) (w:=ind (winner ≠ e.lane)) text rfl rfl rfl (ind_zero (not_not.mpr wins)) ?_
    refine Go.alu (pc:=156) text rfl rfl rfl rfl rfl rfl ?_
    refine init_word (pc:=157) (x:=264) text area rfl rfl rfl (by decide) rfl rfl rfl ?_
    refine Go.sel ?_ next
    repeat' first | exact True.intro | refine And.intro rfl ?_
  · simp only [stageCorrections,if_neg wins,List.nil_append,List.cons_append,List.append_assoc]
    refine Go.alu (pc:=135) text rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu (pc:=136) text rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu (pc:=137) text rfl rfl rfl rfl rfl rfl ?_
    refine Go.past (pc:=138) text rfl rfl rfl rfl ?_
    refine elect (pc:=139) text rfl rfl pick ?_
    refine Go.alu (pc:=140) text rfl rfl rfl rfl rfl ind_not ?_
    refine Go.taken (pc:=141) (w:=ind (winner ≠ e.lane)) text rfl rfl rfl (ind_ne.mpr wins) ?_
    refine elect (pc:=145) text rfl rfl pick ?_
    refine Go.alu (pc:=146) text rfl rfl rfl rfl rfl ind_not ?_
    refine Go.taken (pc:=147) (w:=ind (winner ≠ e.lane)) text rfl rfl rfl (ind_ne.mpr wins) ?_
    refine Go.alu (pc:=150) text rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu (pc:=151) text rfl rfl rfl rfl rfl rfl ?_
    refine Go.past (pc:=152) text rfl rfl rfl rfl ?_
    refine elect (pc:=153) text rfl rfl pick ?_
    refine Go.alu (pc:=154) text rfl rfl rfl rfl rfl ind_not ?_
    refine Go.taken (pc:=155) (w:=ind (winner ≠ e.lane)) text rfl rfl rfl (ind_ne.mpr wins) ?_
    refine Go.sel ?_ (Go.mono next (by omega))
    repeat' first | exact True.intro | refine And.intro rfl ?_

#print axioms stageCorrections_path
end Lachesis.FA4SplitContext.Tile
