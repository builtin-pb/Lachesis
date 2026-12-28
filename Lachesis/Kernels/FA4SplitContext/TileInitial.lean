import Kernels.FA4SplitContext.TileLoads

/-! # Initial prefix scan of the scheduler warp -/

namespace Lachesis.FA4SplitContext.Tile
open Front Lachesis.Flow Prepare

def first (c : FA4SplitContext.Call) (l x : Nat) : Regs :=
  [(1,x),(2,l),(3,c.grid),(33,c.base .cuQ),(34,c.base .counts),(35,c.base .counter),
    (37,1024),(130,3392),(137,3400),(43,15)]

def endsAt (c : FA4SplitContext.Call) (l x : Nat) (r : Scan := .scheduler) : Regs :=
  (r.source+47,scanned (c.contribution 0) 31)::(r.source+46,scanned (c.contribution 0) l)::
    (r.source+20,16)::operands r c l 0 x

def initScan {L} (e : Env Reg L) (c : FA4SplitContext.Call) (M : Buffer → Nat → List L) (A : Nat → List L) :=
  read 370 (A 17) c.batch :: (loads e M .scheduler c 0 ++
    read 402 (A 16) 16 :: rounds e 404 4 (c.contribution 0))

variable {L : Type} {e : Env Nat L} {n m x : Nat} {tail : List (Entry L)}
  {M : Buffer → Nat → List L} {A : Nat → List L}
  {c : FA4SplitContext.Call} {p f a : Launched}
  (text : OfText e forward.line 5309 0) (H : Host c p f a) (G : Layout e c M A)

include text H G

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem initial_rounds (r : Scan) (init : r ≠ .suffix)
    (next : Walk e n (r.pc+49) (m+6) (endsAt c e.lane x r) tail) :
    Walk e (n+23) (r.pc+26) m (operands r c e.lane 0 x)
      (read (r.pc+26) (A 16) 16 :: (rounds e (r.pc+28) 4 (c.contribution 0) ++ tail)) := by
  have l := e.lane.isLt
  obtain ⟨h0,h1,h2,h4,h8,h16⟩ := H.scan_bounds (Nat.zero_le _) l
  let v := c.contribution 0
  cases r
  case suffix => exact (init rfl).elim
  all_goals
    refine get (v:=16) text rfl rfl rfl (G.args 16 (by simp)) (by decide) ?_
    refine Go.alu text rfl rfl rfl rfl rfl (product H (Nat.zero_le _) l) ?_
    refine left text v rfl rfl rfl (h0.trans_lt (by decide)) (by decide) ?_
    refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu text rfl rfl rfl rfl rfl (add_first l (h1.trans_lt (by decide))) ?_
    refine left text (up 1 v) rfl rfl rfl (h1.trans_lt (by decide)) (by decide) ?_
    refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu text rfl rfl rfl rfl rfl (add_left l (by decide : 0 < 2) (by decide) (h2.trans_lt (by decide))) ?_
    refine left text (up 2 (up 1 v)) rfl rfl rfl (h2.trans_lt (by decide)) (by decide) ?_
    refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu text rfl rfl rfl rfl rfl (add_left l (by decide : 0 < 4) (by decide) (h4.trans_lt (by decide))) ?_
    refine left text (up 4 (up 2 (up 1 v))) rfl rfl rfl (h4.trans_lt (by decide)) (by decide) ?_
    refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu text rfl rfl rfl rfl rfl (add_left l (by decide : 0 < 8) (by decide) (h8.trans_lt (by decide))) ?_
    refine left text (up 8 (up 4 (up 2 (up 1 v)))) rfl rfl rfl (h8.trans_lt (by decide)) (by decide) ?_
    refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu text rfl rfl rfl rfl rfl (add_left l (by decide : 0 < 16) (by decide) (h16.trans_lt (by decide))) ?_
    refine gather (j:=31) text (scanned v) rfl rfl rfl rfl
      (h16.trans_lt (by decide)) (by decide) ?_
    refine Go.sel ?_ next
    repeat' first | exact True.intro | refine And.intro rfl ?_
  
set_option maxHeartbeats 1200000 in
theorem initial_scan
    (next : Walk e n 425 (m+7) (endsAt c e.lane x) tail) :
    Walk e (n+55) 370 m (first c e.lane x) (initScan e c M A ++ tail) := by
  have lane := e.lane.isLt
  have B := H.batch_le
  have active : (e.lane.val ≠ 31 ∧ e.lane.val < c.batch) ↔ e.lane.val < c.batch := by omega
  simp only [initScan,List.cons_append,List.append_assoc]
  refine get (pc:=370) (v:=c.batch) text rfl rfl rfl (G.args 17 (by simp)) (by omega) ?_
  refine Go.alu (pc:=371) text rfl rfl rfl rfl rfl (a_mov x) ?_
  refine Go.alu (pc:=372) text rfl rfl rfl rfl rfl (a_mov e.lane) ?_
  refine Go.alu (pc:=373) (w:=ind (e.lane.val < c.batch)) text rfl rfl rfl rfl rfl
    (by rw [a_lts,toInt_small (by omega),toInt_small (by omega)]; simp only [Int.ofNat_lt]) ?_
  refine Go.alu (pc:=374) (w:=ind (e.lane.val ≠ 31)) text rfl rfl rfl rfl rfl
    (by rw [a_ne,Nat.mod_eq_of_lt (show e.lane.val < 2^32 by omega)]; rfl) ?_
  refine Go.alu (pc:=375) (w:=ind (e.lane.val < c.batch)) text rfl rfl rfl rfl rfl
    (by rw [ind_and]; simp only [active]) ?_
  refine Go.sel (b':=(316,ind (0+e.lane.val < c.batch))::(313,0+e.lane.val)::frame .scheduler c e.lane 0 x) ?_ ?_
  · rw [Nat.zero_add]
    repeat' first | exact True.intro | refine And.intro rfl ?_
  refine inputs (x:=x) text H G (Nat.zero_le _) .scheduler (fun _ => rfl) ?_
  exact initial_rounds text H G .scheduler (by decide) next

end Lachesis.FA4SplitContext.Tile

#print axioms Lachesis.FA4SplitContext.Tile.initial_scan
