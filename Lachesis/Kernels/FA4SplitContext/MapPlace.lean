import Kernels.FA4SplitContext.MapStorage
import Kernels.FA4SplitContext.MapCopy
import Kernels.FA4SplitContext.TileMeet

/-! # Workspace setup before W14's first scan, even if idle -/

namespace Lachesis.FA4SplitContext.Tile
open Front Lachesis.Flow Prepare

variable {L : Type} {e : Env Reg L} {n m x : Nat} {P D : Nat → List L} {ls : List L}
  {rs : Regs} {tail : List (Entry L)} {c : FA4SplitContext.Call}

def prepareSlot (e : Env Reg L) (P D : Nat → List L) (b : Nat) (winner : Fin 32) :=
  exchange e 758 (fun _ => 0) ::
    if winner = e.lane then copyMap P D b else []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1300000 in
theorem place (text : OfText e forward.line 5309 0)
    (slot : Slot e (c.base .maps + 128*x) P D ls) (b : Nat)
    (hx : x < c.slots) (hi : c.slots < 2^31) {winner : Fin 32}
    (pick : e.elected full = some winner)
    (live : ∀ k v, rs.lookup k = some v → k < 648)
    (src : rs.lookup 32 = some (2^18*12)) (idx : rs.lookup 1 = some x)
    (cy : rs.lookup 4 = some 0) (cz : rs.lookup 5 = some 0)
    (nx : rs.lookup 3 = some c.grid) (ny : rs.lookup 6 = some 1)
    (count : rs.lookup 14 = some c.slots) (stride : rs.lookup 13 = some 16)
    (dst : rs.lookup 16 = some (c.base .maps))
    (next : Walk e n 773 (m+1) ((659,c.base .maps + 128*x)::(654,x)::(648,x)::rs) tail) :
    Walk e (n+28) 744 m rs (prepareSlot e P D b winner ++ tail) := by
  have room := slot.room
  have xlo := hx.trans hi
  refine Go.alu (pc:=744) (ns:=[x]) (w:=x) text rfl rfl (by simp [vals,opd,List.lookup_cons,idx]) rfl rfl rfl ?_
  refine Go.alu (pc:=745) (ns:=[0]) (w:=0) text rfl rfl (by simp [vals,opd,List.lookup_cons,cy]) rfl rfl rfl ?_
  refine Go.alu (pc:=746) (ns:=[0]) (w:=0) text rfl rfl (by simp [vals,opd,List.lookup_cons,cz]) rfl rfl rfl ?_
  refine Go.alu (pc:=747) (ns:=[c.grid]) (w:=c.grid) text rfl rfl (by simp [vals,opd,List.lookup_cons,nx]) rfl rfl rfl ?_
  refine Go.alu (pc:=748) (ns:=[1]) (w:=1) text rfl rfl (by simp [vals,opd,List.lookup_cons,ny]) rfl rfl rfl ?_
  refine Go.alu (pc:=749) (w:=0) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=750) (w:=x) text rfl rfl rfl rfl rfl (by rw [a_mad]; simp; omega) ?_
  refine Go.alu (pc:=751) (w:=1) text rfl rfl (ns:=[c.slots,x]) (by simp [vals,opd,List.lookup_cons,count]) rfl rfl
    (by rw [a_gts,toInt_small xlo,toInt_small hi,ind_one (by omega)]) ?_
  refine Go.taken (pc:=752) text rfl rfl rfl (by decide : 1 ≠ 0) ?_
  refine Go.alu (pc:=754) (w:=x) text rfl rfl rfl rfl rfl
    (by simp [AluOp.apply,toInt_small xlo,ofInt_nat (show x < 2^64 by omega)]) ?_
  refine Go.alu (pc:=755) (w:=16*x) (ns:=[16,x]) text rfl rfl
    (by simp [vals,opd,List.lookup_cons,stride]) rfl rfl (by rw [a_mul,Nat.mod_eq_of_lt (by omega)]) ?_
  refine Go.alu (pc:=756) (w:=128*x) text rfl rfl rfl rfl rfl
    (by rw [a_shl (P:=8) rfl]; omega) ?_
  refine Go.alu (pc:=757) (w:=c.base .maps+128*x) (ns:=[c.base .maps,128*x]) text rfl rfl
    (by simp [vals,opd,List.lookup_cons,dst]) rfl rfl (by rw [a_add,Nat.mod_eq_of_lt (by omega)]) ?_
  refine elect (pc:=758) text rfl rfl pick ?_
  refine Go.alu (pc:=759) text rfl rfl rfl rfl rfl ind_not ?_
  have keep : Walk e n 773 (m+1)
      ((662,ind (winner ≠ e.lane))::(661,ind (winner = e.lane))::(660,winner.val)::
       (659,c.base .maps + 128*x)::(658,128*x)::(657,16*x)::(656,x)::(655,1)::(654,x)::
       (653,0)::(652,1)::(651,c.grid)::(650,0)::(649,0)::(648,x)::rs) tail := by
    intro s hs
    apply next s
    refine ⟨hs.pc,hs.mt,?_,trivial⟩
    intro k v hk
    apply hs.kn
    by_cases a : k = 659
    · subst k; exact hk
    by_cases b : k = 654
    · subst k; exact hk
    by_cases d : k = 648
    · subst k; exact hk
    simp only [List.lookup_cons, beq_eq_false_iff_ne.mpr a, beq_eq_false_iff_ne.mpr b, beq_eq_false_iff_ne.mpr d] at hk
    have lt := live _ _ hk
    have skip (j : Nat) (hj : 648 ≤ j) : (k == j) = false := by simp; omega
    simp (disch := omega) only [List.lookup_cons,skip,hk]
  by_cases wins : winner = e.lane
  · rw [ite_eq_left wins]
    refine Go.past (pc:=760) (w:=ind (winner ≠ e.lane)) text rfl rfl rfl
      (ind_zero (not_not.mpr wins)) ?_
    refine copy_map text slot b src rfl keep ?_
    intro k v hk
    by_contra! ge
    have skip (j : Nat) (hj : j < 663) : (k == j) = false := by simp; omega
    simp (disch := omega) only [List.lookup_cons,skip] at hk
    exact absurd (live _ _ hk) (by omega)
  · rw [ite_eq_right wins]
    refine Go.taken (pc:=760) (w:=ind (winner ≠ e.lane)) text rfl rfl rfl (ind_ne.mpr wins) ?_
    exact Go.mono keep (by omega)

#print axioms place
end Lachesis.FA4SplitContext.Tile
