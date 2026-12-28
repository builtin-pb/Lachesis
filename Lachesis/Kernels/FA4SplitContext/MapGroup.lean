import Kernels.FA4SplitContext.MapLengths
import Kernels.FA4SplitContext.MapWalk

/-! # The elected loader drains bulk readers before reusing the descriptor -/

namespace Lachesis.FA4SplitContext.Tile.Loader
open Front Flow Prepare
variable {L : Type} {e : Env Nat L} {n m pc : Nat} {tail : List (Entry L)} {r : Regs}
  (text : OfText e forward.line 5309 0)

def mark (pc : Nat) (y : Ev L) : Entry L :=
  {pc, shape := fun _ r => r = ⟨[[y]],[]⟩}

include text in
theorem issue {op : Instr Reg} {y : Ev L} (hp : Nat.blt pc 5309)
    (code : forward.line pc = (none,op))
    (ev : ∀ s u v, Instr.step e s u v op = some (⟨[[y]],[]⟩,s.adv))
    (next : Walk e n (pc+1) m r tail) :
    Walk e (n+1) pc m r (mark pc y :: tail) := by
  refine act text hp code (fun _ _ => ⟨.all,.all,_,_,ev _ _ _⟩) ?_
  rintro s out z hs ⟨u,v,h⟩
  rw [ev] at h
  cases h
  exact ⟨rfl,fun _ => ⟨_,_,hs.next,next⟩⟩

def group (e : Env Reg L) (winner : Fin 32) (ls : List L) (c : FA4SplitContext.Call)
    (k : KLaunch) (b : Nat) : List (Entry L) :=
  exchange e 990 (fun _ => 0) ::
    ((if winner = e.lane then [mark 993 (.commitGroup true),mark 994 (.asyncWait (.groupRead 0))] else []) ++
      warpSync e 995 :: exchange e 996 (fun _ => 0) ::
      ((if winner = e.lane then replacements ls c k b else []) ++
        [warpSync e 1012,fenceAt 1013 (.tmapRelease none)]))

variable {c : FA4SplitContext.Call} {p f a : Launched} {tid x b pair h s prev i j : Nat}
  {winner : Fin 32} {ls : List L}
  (H : Host c p f a) (pick : e.elected full = some winner)

include text in
private theorem publish
    (next : Walk e n 1014 (m+1) r tail) :
    Walk e (n+2) 1012 m r (warpSync e 1012 :: fenceAt 1013 (.tmapRelease none) :: tail) := by
  refine warp_bar (pc:=1012) text rfl rfl ?_
  exact plain_fence (pc:=1013) text rfl rfl next

include text H pick in
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 32768 in
theorem group_walk (hb : b < c.batch)
    (mem : e.bytes (.sp .global) 128 128 (c.base .maps + 128*x) = some ls)
    (len : ls.length = 128) (maps : e.mapOf = f.ℓ.mapOf) (room : c.base .maps + 128*x < 2^64)
    (next : Walk e n 1014 (m+4) (lengths c tid x b pair h s prev i j 1) tail) :
    Walk e (n+24) 990 m (lengths c tid x b pair h s prev i j 1)
      (group e winner ls c f.ℓ b ++ tail) := by
  simp only [group,List.cons_append,List.append_assoc,List.nil_append]
  refine elect (pc:=990) text rfl rfl pick ?_
  refine Go.alu (pc:=991) text rfl rfl rfl rfl rfl ind_not ?_
  by_cases wins : winner = e.lane
  · simp only [if_pos wins,List.cons_append,List.nil_append]
    refine Go.past (pc:=992) (w:=ind (winner ≠ e.lane)) text rfl rfl rfl (ind_zero (not_not.mpr wins)) ?_
    refine issue (pc:=993) text rfl rfl (fun _ _ _ => rfl) ?_
    refine issue (pc:=994) text rfl rfl (fun _ _ _ => rfl) ?_
    refine warp_bar (pc:=995) text rfl rfl ?_
    refine elect (pc:=996) text rfl rfl pick ?_
    refine Go.alu (pc:=997) text rfl rfl rfl rfl rfl ind_not ?_
    refine Go.past (pc:=998) (w:=ind (winner ≠ e.lane)) text rfl rfl rfl (ind_zero (not_not.mpr wins)) ?_
    refine edit_sequence H text mem len maps hb room rfl rfl rfl rfl rfl rfl rfl ?_
    refine Go.sel ?_ (publish text next)
    repeat' first | exact True.intro | refine And.intro rfl ?_
  · simp only [if_neg wins,List.nil_append]
    refine Go.taken (pc:=992) (w:=ind (winner ≠ e.lane)) text rfl rfl rfl (ind_ne.mpr wins) ?_
    refine warp_bar (pc:=995) text rfl rfl ?_
    refine elect (pc:=996) text rfl rfl pick ?_
    refine Go.alu (pc:=997) text rfl rfl rfl rfl rfl ind_not ?_
    refine Go.taken (pc:=998) (w:=ind (winner ≠ e.lane)) text rfl rfl rfl (ind_ne.mpr wins) ?_
    refine Go.mono (Go.sel ?_ (publish text next)) (by omega)
    repeat' first | exact True.intro | refine And.intro rfl ?_

end Lachesis.FA4SplitContext.Tile.Loader

#print axioms Lachesis.FA4SplitContext.Tile.Loader.group_walk
