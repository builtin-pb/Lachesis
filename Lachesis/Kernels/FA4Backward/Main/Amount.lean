import Kernels.FA4Backward.Main.Warm

/-! # Remaining query tiles

The first dV has already been issued. Register 786 is therefore the
number of further dV products. There is always a last dK and a last
dQ, even if the loop body is skipped.
-/

namespace Lachesis.Backward.Main.Issuer
open Front Setup Script Lachesis.Flow Chunks Main.Bundle

variable {S : Launches} {D : Setup S} {t : S.Thread} {i n m : Nat}
  {f : List Act} {done : List Record → Prop} {log : List Record}

set_option maxRecDepth 24576
set_option maxHeartbeats 2400000

def more (D : Setup S) (t : S.Thread) := work D t - 1

def acc (i : Nat) := ind (i ≠ 0)

theorem acc_small (i : Nat) : acc i < 2 := by unfold acc ind; split <;> decide

def phase (D : Setup S) (t : S.Thread) (i : Nat) : Regs :=
  [(795,i%2),(794,i%2),(793,i%2),(792,i%2),(791,(i+1)%2),
   (766,acc i),(789,(1024+99328)/16),(786,more D t)] ++ saved D t

def cursor (D : Setup S) (t : S.Thread) (i : Nat) : Regs :=
  [(800,i),(799,(i+1)%2),(798,(i+1)%2),(797,dqLow 148480 0),(796,dqLow 181248 0)]
    ++ phase D t i

theorem cursorLive (D : Setup S) (t : S.Thread) (i : Nat) : Live 801 (cursor D t i) :=
  ⟨rfl,by trivial⟩

theorem phaseLive (D : Setup S) (t : S.Thread) (i : Nat) : Live 796 (phase D t i) :=
  ⟨rfl,by trivial⟩

theorem amount (h : Active D t) :
    work D t = more D t + 1 ∧ more D t < 2^17 := by
  have w := h.tiles
  unfold more
  omega

private theorem dropTemps {x873 x872 x871 x870 x869 x868 x867 x866 x865 x864 x863 x862 x861 x860 x859 x858 x857 x856 x853 x852 x851 x850 : Nat} :
    Keeps ((786,more D t)::(785,x873)::(784,x872)::(783,x871)::(782,x870)::
      (781,x869)::(780,x868)::(779,x867)::(778,x866)::(777,x865)::(776,x864)::
      (775,x863)::(774,x862)::(773,x861)::(772,x860)::(771,x859)::(770,x858)::
      (769,x857)::(768,x856)::(766,0)::(765,x853)::(764,x852)::
      (763,x851)::(762,x850)::saved D t)
      ((786,more D t)::(766,0)::saved D t) := by trivial

private def before (D : Setup S) (t : S.Thread) (x : Nat) : Regs :=
  [(795,0),(794,0),(793,0),(792,0),(791,1),(790,x),(789,6272),(788,6272),
   (787,1024+99328),(786,more D t),(766,0)] ++ saved D t

private theorem keepPhase {x : Nat} :
    Keeps (before D t x) (phase D t 0) := by trivial

private theorem keepCursor {x : Nat} :
    Keeps ([(800,0),(766,0),(792,0),(791,1),(793,0),(794,0),(799,1),(798,1),
      (795,0),(797,9856),(796,11904)] ++ before D t x) (cursor D t 0) := by trivial

theorem s1068 (h : Active D t) (e : block t%2 = 0)
    (empty : more D t = 0 → ∀ l, (script t done).Walk t (round 2)
      n 1333 m (phase D t 0) f l)
    (go : 0 < more D t → ∀ l, (script t done).Walk t (round 2)
      n 1002 m (cursor D t 0) f l) :
    (script t done).Walk t (round 2) (n+46) 956 m (saved D t)
      (waitAt t 320 0::f) log := by
  have hp : pairX D t < D.c.pairs := (D.main_bounds t h.launch).2.1
  have hc := D.inv.sizes
  have tx := h.text
  let x850 := AluOp.apply (.shr 32 true) [D.c.queries,31]
  let x851 := AluOp.apply (.shr 32 false) [x850,27]
  let x852 := AluOp.apply (.add 32) [D.c.queries,x851]
  let x853 := AluOp.apply (.shr 32 true) [x852,5]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x850) rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x851) rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x852) rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x853) rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=0) rfl ?_
  refine waitAt_step h (p:=320) (l:=767) ⟨rfl,by trivial⟩ rfl rfl rfl rfl (by decide) (by decide) rfl ?_
  intro l
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=pairX D t) rfl ?_
  let x857 := AluOp.apply (.shl 32) [pairX D t,8]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x857) rfl ?_
  let x858 := AluOp.apply (.add 32) [D.c.queries,x857]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x858) rfl ?_
  let x859 := AluOp.apply (.sub 32) [x858,D.c.keys]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x859) rfl ?_
  let x860 := AluOp.apply (.shl 32) [x859,2]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x860) rfl ?_
  let x861 := AluOp.apply (.shr 32 true) [x860,31]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x861) rfl ?_
  let x862 := AluOp.apply (.shr 32 false) [x861,25]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x862) rfl ?_
  let x863 := AluOp.apply (.add 32) [x860,x862]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x863) rfl ?_
  let x864 := AluOp.apply (.shr 32 true) [x863,7]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x864) rfl ?_
  let x865 := AluOp.apply (.max 32 true) [x864,0]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x865) rfl ?_
  let x866 := AluOp.apply (.not 32) [x865]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x866) rfl ?_
  let x867 := AluOp.apply (.setp .gt 32 true) [D.c.queries,4294967295]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x867) rfl ?_
  let x868 := AluOp.apply (.shl 32) [x853,7]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x868) rfl ?_
  let x869 := AluOp.apply (.shl 32) [D.c.queries,2]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x869) rfl ?_
  let x870 := AluOp.apply (.setp .ne 32 false) [x869,x868]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x870) rfl ?_
  let x871 := AluOp.apply (.and 1) [x867,x870]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x871) rfl ?_
  let x872 := AluOp.apply (.selp) [1,0,x871]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x872) rfl ?_
  let x873 := AluOp.apply (.add 32) [x853,x872]
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=x873) rfl ?_
  have tile : x873 = D.c.tiles :=
    (upper hc (limit:=x873) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl).2.2.2
  have first : x865 = firstTile D t :=
    (lower hc hp (first:=x865) rfl rfl rfl rfl rfl rfl rfl rfl rfl).2.1
  have sub : AluOp.apply (.add 32) [x873,x866] = more D t := by
    have ub := (Layout.widths hc).2.2.2.1
    have pos := h.tiles
    unfold x866 more
    unfold work at pos ⊢
    rw [a_not,first,a_add,tile,Nat.mod_eq_of_lt (by omega : firstTile D t < 2^32)]
    omega
  refine Go.alu tx rfl rfl rfl rfl rfl sub ?_
  refine Go.sel (dropTemps (D:=D) (t:=t)) ?_
  have hs : AluOp.apply (.add 32) [base t,99328] = 1024+99328 := by
    rw [h.offset (by decide),base,e]
    rfl
  refine Go.alu tx rfl rfl rfl rfl rfl hs ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=6272) rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=6272) rfl ?_
  have test : AluOp.apply (.setp .lt 32 true) [more D t,1] = ind (more D t = 0) := by
    have bound := (amount h).2
    rw [a_lts,signed_nat (by omega),signed_nat (by decide)]
    unfold ind
    split <;> split <;> omega
  refine Go.alu tx rfl rfl rfl rfl rfl test ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=1) rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=0) rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=0) rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=0) rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=0) rfl ?_
  by_cases z : more D t = 0
  · refine Go.taken tx rfl rfl (w:=ind (more D t = 0)) rfl (by simp [ind,z]) ?_
    exact Go.sel (keepPhase (x:=ind (more D t = 0))) ((empty z l).mono (by omega))
  refine Go.past tx rfl rfl (w:=ind (more D t = 0)) rfl (ind_zero z) ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=11904) rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=9856) rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=0) rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=1) rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=1) rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=0) rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=0) rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=1) rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=0) rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=0) rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=0) rfl ?_
  exact Go.sel (keepCursor (x:=ind (more D t = 0))) (go (by omega) l)

end Lachesis.Backward.Main.Issuer
#print axioms Lachesis.Backward.Main.Issuer.s1068
