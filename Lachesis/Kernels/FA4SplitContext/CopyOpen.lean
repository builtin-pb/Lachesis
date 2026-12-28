import Kernels.FA4SplitContext.CopyPolicy
import Kernels.FA4SplitContext.CorrTrim

/-! # Empty and full phase tests on the first key block -/
namespace Lachesis.FA4SplitContext.Tile.Loader
open Front Lachesis.Flow Prepare Corr.Fix
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {m n tid x b pair h s prev i j flag lo hi : Nat}
  {tail : List (Entry (Option Nat × Loc))} {winner : Fin 32}

def startBlock (c : FA4SplitContext.Call) (tid x b pair h s prev i j flag lo hi : Nat) : Regs :=
  (902,1024+fullOff j)::(897,hi-1)::(895,hi)::(893,lo)::startKeys c tid x b pair h s prev i j flag

def beginKV {L : Type} (e : Env Reg L) (B : Nat → Nat → List L)
    (winner : Fin 32) (pc j tx : Nat) :=
  observe pc (B (emptyOff j) 8) (Phase.odd .parity (producer j)) ::
  observe (pc+2) (B (fullOff j) 8) (Phase.odd .parity (producer j)) ::
  byWinner e winner (pc+3) (release (pc+7) (B (fullOff j) 8) tx)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem open_keys (H : History c S p f a) (ht : t.1.val = 1)
    (pick : (S.prog.env t).elected full = some winner)
    (pos : 0 < hi) (bound : hi ≤ 1024)
    (next : Walk (S.prog.env t) n 1051 (m+1) (startBlock c tid x b pair h s prev i j flag lo hi) tail) :
    Walk (S.prog.env t) (n+12) 1039 m
      ((895,hi)::(893,lo)::startKeys c tid x b pair h s prev i j flag)
      (beginKV (S.prog.env t) (shared t.2.1.val) winner 1043 j 24576 ++ tail) := by
  have text := Tile.text H ht
  have em := (drains H ht).ring j
  have fu := word H ht (off:=fullOff j) (by unfold fullOff; omega) (by unfold fullOff; omega)
  have el : emptyOff j ≤ 88 := by unfold emptyOff; omega
  have fl : fullOff j ≤ 56 := by unfold fullOff; omega
  simp only [beginKV,byWinner,List.cons_append,List.append_assoc]
  refine Go.alu (w:=hi-1) text rfl rfl rfl rfl rfl (by rw [a_add];omega) ?_
  refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (w:=1024+emptyOff j) text rfl rfl rfl rfl rfl (empty_addr j) ?_
  refine wait text rfl rfl (disp (j:=0) rfl rfl (by omega)) em rfl ?_
  refine Go.alu (w:=1024+fullOff j) text rfl rfl rfl rfl rfl ?_ ?_
  · simp only [a_add,a_shl (k:=3) (w:=32) (P:=8) rfl,fullOff]
    omega
  refine wait text rfl rfl (disp (j:=0) rfl rfl (by omega)) fu rfl ?_
  refine elect text rfl rfl pick ?_
  refine Go.alu text rfl rfl rfl rfl rfl ind_not ?_
  by_cases wins : winner = (S.prog.env t).lane
  · simp only [if_pos wins,List.cons_append,List.nil_append]
    refine Go.past (w:=ind (winner ≠ (S.prog.env t).lane)) text rfl rfl rfl
      (ind_zero (not_not.mpr wins)) ?_
    refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
    refine arrive text rfl rfl (disp (j:=0) rfl rfl (by omega)) fu rfl rfl (by decide) fun _ => ?_
    refine Go.sel ?_ next
    repeat' first | exact True.intro | refine And.intro rfl ?_
  · simp only [if_neg wins,List.nil_append]
    refine Go.taken (w:=ind (winner ≠ (S.prog.env t).lane)) text rfl rfl rfl (ind_ne.mpr wins) ?_
    refine Go.mono (Go.sel ?_ next) (by omega)
    repeat' first | exact True.intro | refine And.intro rfl ?_

end Lachesis.FA4SplitContext.Tile.Loader
#print axioms Lachesis.FA4SplitContext.Tile.Loader.open_keys
