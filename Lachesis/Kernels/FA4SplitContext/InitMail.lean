import Kernels.FA4SplitContext.InitPrefetch

/-! # Elected creation of synchronization objects in warp zero -/

namespace Lachesis.FA4SplitContext.Tile
open Front Flow Prepare

variable {L : Type} {e : Env Reg L} {n m tid x : Nat} {c : FA4SplitContext.Call}
  {B : Nat → Nat → List L} {winner : Fin 32} {tail : List (Entry L)}
  (text : OfText e forward.line 5309 0) (area : SetupArea e B)
  (pick : e.elected full = some winner) (peers : e.peers full = 32)

def stageMail (e : Env Reg L) (B : Nat → Nat → List L) (won : Prop) [Decidable won] : List (Entry L) :=
  initFence 160 :: barrier e 161 :: exchange e 163 (fun _ => 0) ::
  ((if won then [fresh 167 (B 2368 8) ⟨1,by decide⟩] else []) ++
  exchange e 171 (fun _ => 0) ::
  ((if won then [fresh 175 (B 2376 8) ⟨512,by decide⟩] else []) ++
  initFence 176 :: barrier e 177 :: []))

include text area pick peers in
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 16384 in
theorem stageMail_path (next : Walk e n 178 (m+4) ((137,3400)::(130,3392)::baseRegs c tid x 0) tail) :
    Walk e (n+20) 158 m (baseRegs c tid x 0) (stageMail e B (winner = e.lane) ++ tail) := by
  by_cases wins : winner = e.lane
  · simp only [stageMail,if_pos wins,List.nil_append,List.cons_append,List.append_assoc]
    refine Go.alu (pc:=158) text rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu (pc:=159) text rfl rfl rfl rfl rfl rfl ?_
    refine fence (pc:=160) text rfl rfl ?_
    refine sync (pc:=161) text peers rfl rfl ?_
    refine Go.past (pc:=162) text rfl rfl rfl rfl ?_
    refine elect (pc:=163) text rfl rfl pick ?_
    refine Go.alu (pc:=164) text rfl rfl rfl rfl rfl ind_not ?_
    refine Go.past (pc:=165) (w:=ind (winner ≠ e.lane)) text rfl rfl rfl (ind_zero (not_not.mpr wins)) ?_
    refine Go.alu (pc:=166) text rfl rfl rfl rfl rfl rfl ?_
    refine init_word (pc:=167) (x:=2368) text area rfl rfl rfl (by decide) rfl rfl rfl ?_
    refine Go.alu (pc:=168) text rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu (pc:=169) text rfl rfl rfl rfl rfl rfl ?_
    refine Go.past (pc:=170) text rfl rfl rfl rfl ?_
    refine elect (pc:=171) text rfl rfl pick ?_
    refine Go.alu (pc:=172) text rfl rfl rfl rfl rfl ind_not ?_
    refine Go.past (pc:=173) (w:=ind (winner ≠ e.lane)) text rfl rfl rfl (ind_zero (not_not.mpr wins)) ?_
    refine Go.alu (pc:=174) text rfl rfl rfl rfl rfl rfl ?_
    refine init_word (pc:=175) (x:=2376) text area rfl rfl rfl (by decide) rfl rfl rfl ?_
    refine fence (pc:=176) text rfl rfl ?_
    refine sync (pc:=177) text peers rfl rfl ?_
    refine Go.sel ?_ next
    repeat' first | exact True.intro | refine And.intro rfl ?_
  · simp only [stageMail,if_neg wins,List.nil_append,List.cons_append,List.append_assoc]
    refine Go.alu (pc:=158) text rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu (pc:=159) text rfl rfl rfl rfl rfl rfl ?_
    refine fence (pc:=160) text rfl rfl ?_
    refine sync (pc:=161) text peers rfl rfl ?_
    refine Go.past (pc:=162) text rfl rfl rfl rfl ?_
    refine elect (pc:=163) text rfl rfl pick ?_
    refine Go.alu (pc:=164) text rfl rfl rfl rfl rfl ind_not ?_
    refine Go.taken (pc:=165) (w:=ind (winner ≠ e.lane)) text rfl rfl rfl (ind_ne.mpr wins) ?_
    refine Go.alu (pc:=168) text rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu (pc:=169) text rfl rfl rfl rfl rfl rfl ?_
    refine Go.past (pc:=170) text rfl rfl rfl rfl ?_
    refine elect (pc:=171) text rfl rfl pick ?_
    refine Go.alu (pc:=172) text rfl rfl rfl rfl rfl ind_not ?_
    refine Go.taken (pc:=173) (w:=ind (winner ≠ e.lane)) text rfl rfl rfl (ind_ne.mpr wins) ?_
    refine fence (pc:=176) text rfl rfl ?_
    refine sync (pc:=177) text peers rfl rfl ?_
    refine Go.sel ?_ (Go.mono next (by omega))
    repeat' first | exact True.intro | refine And.intro rfl ?_

#print axioms stageMail_path
end Lachesis.FA4SplitContext.Tile
