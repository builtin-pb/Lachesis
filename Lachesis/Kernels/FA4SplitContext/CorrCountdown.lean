import Kernels.FA4SplitContext.CorrReady

/-! # Exactly one fewer correction than key blocks
On entry to the loop the two's complement register is -(t+1), with t
corrections remaining. The loop exits on the word -1. -/
namespace Lachesis.FA4SplitContext.Corr.Fix
open Front Flow Prepare Tile

variable {L : Type} {e : Env Reg L} {n m tid x b q h s : Nat} {tail : List (Entry L)}
  {c : FA4SplitContext.Call} {p f a : Launched} (text : OfText e forward.line 5309 0)

def turns (c : FA4SplitContext.Call) (b s : Nat) :=
  let w := c.width b (c.count b)
  let lo := s*w
  min (lo+w) (c.n b) - lo - 1

def loopPC (i : Nat) := if i = 0 then 4031 else 3564

def run (i : Nat) (r : Regs) : Regs :=
  if i = 0 then r else (3202,2^32-1-i)::r

theorem few (H : Host c p f a) (hb : b < c.batch) (hs : s < c.count b) : turns c b s < 1024 := by
  obtain ⟨_,_,_,_,_,lt,le,_⟩ := H.block_bounds hb hs
  dsimp only [turns]
  omega

private theorem pre {lo hi : Nat} (l : lo < hi) (u : hi ≤ 1024) :
    (AluOp.add 32).apply [hi,(AluOp.not 32).apply [lo]] = hi-lo-1 ∧
    (AluOp.setp .lt 32 true).apply [hi-lo-1,1] = ind (hi-lo-1 = 0) ∧
    (AluOp.sub 32).apply [lo,hi] = 2^32-1-(hi-lo-1) := by
  rw [a_add,a_not,a_lts,toInt_small (by omega),toInt_small (by decide),a_sub]
  unfold ofInt ind
  split <;> split <;> omega

include text in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 900000 in
theorem countdown (H : Host c p f a) (hb : b < c.batch) (hs : s < c.count b)
    (next : Walk e n (loopPC (turns c b s)) m (run (turns c b s) (base c tid x b q h s)) tail) :
    Walk e (n+5) 3559 m (base c tid x b q h s) tail := by
  obtain ⟨_,_,_,_,_,lt,le,_⟩ := H.block_bounds hb hs
  obtain ⟨add,cmp,sub⟩ := pre lt le
  refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (w:=turns c b s) text rfl rfl rfl rfl rfl add ?_
  refine Go.alu (w:=ind (turns c b s = 0)) text rfl rfl rfl rfl rfl cmp ?_
  unfold loopPC run at next
  by_cases hz : turns c b s = 0
  · rw [if_pos hz,if_pos hz] at next
    refine Go.taken text rfl rfl rfl (ind_ne.mpr hz) ?_
    exact trim 3 base_low rfl rfl (Go.mono next (by omega))
  rw [if_neg hz,if_neg hz] at next
  refine Go.past text rfl rfl rfl (ind_zero hz) ?_
  refine Go.alu (w:=2^32-1-turns c b s) text rfl rfl rfl rfl rfl sub ?_
  exact trimOne (d:=3202) (v:=2^32-1-turns c b s) 4 base_low rfl rfl rfl next

include text in
theorem advance {r : Regs} (low : Below 3202 r) {i : Nat} (lt : i+1 < 1024)
    (next : Walk e n (loopPC i) m (run i r) tail) :
    Walk e (n+3) 4028 m (run (i+1) r) tail := by
  refine Go.alu (ns:=[2^32-1-(i+1),1]) (w:=2^32-1-i) text rfl rfl rfl rfl rfl
    (by rw [a_add]; omega) ?_
  refine Go.alu (w:=ind (i ≠ 0)) text rfl rfl rfl rfl rfl
    (by rw [a_ne]; unfold ind; split <;> split <;> omega) ?_
  unfold loopPC run at next
  by_cases hz : i = 0
  · rw [if_pos hz,if_pos hz] at next
    refine Go.past text rfl rfl rfl (ind_zero (not_not.mpr hz)) ?_
    exact trim 3 low rfl rfl next
  rw [if_neg hz,if_neg hz] at next
  refine Go.taken text rfl rfl rfl (ind_ne.mpr hz) ?_
  exact trimOne (d:=3202) (v:=2^32-1-i) 3 low rfl rfl rfl next

end Lachesis.FA4SplitContext.Corr.Fix

#print axioms Lachesis.FA4SplitContext.Corr.Fix.countdown
#print axioms Lachesis.FA4SplitContext.Corr.Fix.advance
