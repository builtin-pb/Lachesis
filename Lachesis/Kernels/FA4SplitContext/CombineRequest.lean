import Kernels.FA4SplitContext.CombineCursor

/-! # The prefetch window of the vector loop

k is a multiple of four in the main loop. The candidate at site j is
k+j+3. Its issue is optional, while its commit and wait are mandatory.
In the tail at most three visits remain, including the current visit.
-/

namespace Lachesis.FA4SplitContext.Combine
open Front Flow Prepare

def preclose (j : Fin 5) : Nat :=
  if j.val = 4 then 520 else (site j).start+19

def tested {L : Type} (B : Inputs L) (c : Call) (t sh r h visits : Nat) (j : Fin 5) (k x y : Nat) : Regs :=
  (if j.val = 0 then [(344,0)] else if j.val = 3 then [(433,0)]
    else if j.val = 4 then [(469,0)] else []) ++ primed B c t sh r h visits j k x y

variable {L : Type} {e : Env Reg L} {n m W : Nat} {tail : List (Entry L)}
  {B : Inputs L} {c : Call} {t sh d r h visits k x y : Nat}
  (V : Ready e c t sh d r h visits B) (code : OfText e combine.line 567 W)
include V code

set_option maxHeartbeats 900000 in
theorem test_head (j : Fin 5)
    (next : Walk e n (site j).close m (tested B c t sh r h visits j k x y) tail) :
    Walk e (n+1) (preclose j) m (primed B c t sh r h visits j k x y) tail := by
  have cmp : (AluOp.setp .lt 32 true).apply [h,0] = 0 := by
    have := V.head
    rw [a_lts,toInt_small (by omega),toInt_small (by decide),ind_zero (by omega)]
  fin_cases j
  all_goals
    first
    | exact Go.mono next (by omega)
    | exact Go.alu code rfl rfl rfl rfl rfl cmp next

set_option maxHeartbeats 3800000 in
set_option maxRecDepth 12000 in
theorem request_vector (j : Fin 5) (live : visit j k < visits)
    (aligned : j.val < 4 → k%4 = 0) (last : j.val = 4 → 4*(visits/4) ≤ k)
    (next : Walk e n (preclose j) m (primed B c t sh r h visits j k x y) tail) :
    Walk e (n+9) ((site j).start+10) m (loaded B c t sh r h visits j k x y)
      (candidate ((site j).start+18) (visit j k+3) visits B.src B.dst ++ tail) := by
  have bound := V.live.trans V.vectors.small
  by_cases main : j.val < 4
  · have rem := aligned main
    obtain ⟨l,rfl⟩ : ∃ l : Fin 4, j = l.castSucc := ⟨⟨j.val,main⟩,rfl⟩
    have visitEq : visit l.castSucc k = k+l.val := if_neg (show l.castSucc.val ≠ 4 by omega)
    rw [visitEq] at live ⊢
    let s := k+l.val+3
    let idx := l
    have atSlot : s%4 = (l.val+3)%4 := by unfold s; omega
    fin_cases l
    all_goals
      refine ahead_choice (k:=k) (n:=n+5) code idx V.live V.vectors.small live rfl rfl rfl ?_ ?_
      · intro active below
        rw [candidate,if_pos active,List.singleton_append]
        refine ahead_copy (s:=s) (t:=t) (pitch:=2048*c.queries) (col:=4*(t%32))
          (base:=row_base c r h) (sh:=sh) code idx (below.trans_le V.vectors.small) atSlot
          rfl rfl rfl rfl rfl rfl (V.vectors.fits s below) (V.vectors.room s)
          (V.vectors.read s below) (V.vectors.write s) ?_
        intro v
        refine ⟨some (transfer _ (B.src s) (B.dst s)),tail,⟨rfl,⟨v,rfl⟩,trivial,rfl⟩,
          Go.sel ?_ next⟩
        repeat' first | exact trivial | refine ⟨rfl,?_⟩
      · intro stop
        rw [candidate,if_neg (not_lt.mpr stop),List.nil_append]
        refine Go.mono (Go.sel ?_ next) (by omega)
        repeat' first | exact trivial | refine ⟨rfl,?_⟩
  · have eq : j = 4 := Fin.ext (by change j.val = 4; omega)
    subst j
    have lo := last rfl
    change k < visits at live
    have no : ¬visit 4 k+3 < visits := by change ¬k+3 < visits; omega
    rw [candidate,if_neg no,List.nil_append]
    refine Go.mono (n:=n+3) ?_ (by omega)
    refine tail_choice code bound lo live rfl rfl (Go.sel ?_ next)
    repeat' first | exact trivial | refine ⟨rfl,?_⟩

end Lachesis.FA4SplitContext.Combine
