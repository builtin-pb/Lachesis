import Kernels.FA4SplitContext.MapIdle
import Kernels.FA4SplitContext.Ring

/-! # The loader's final waits and the unmatched expectation

Every CTA reaches F1585. For idle CTAs j = 0 and q = 1. For active
CTAs there were two ring updates per key block and q = 0. The final
expectation belongs to the elected lane only and issues no copy. -/

namespace Lachesis.FA4SplitContext.Tile.Loader
open Front Lachesis.Flow Prepare

variable {L : Type} {e : Env Reg L} {n m j q : Nat} {B : Nat → Nat → List L}
  {winner : Fin 32} (text : OfText e forward.line 5309 0)

structure Drains (e : Env Reg L) (B : Nat → Nat → List L) : Prop where
  ring : ∀ i, e.mbar (.sp .shared) (1024 + emptyOff i) = some (B (emptyOff i) 8)
  empty : e.mbar (.sp .shared) 1048 = some (B 24 8)
  full : e.mbar (.sp .shared) 1032 = some (B 8 8)

theorem drains {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
    (H : History c S p f a) (ht : t.1.val = 1) :
    Drains (S.prog.env t) (shared t.2.1.val) := by
  refine ⟨fun i => ?_,array H ht (off:=24) (k:=8) (n:=8) rfl rfl (by decide) (by decide),
    array H ht (off:=8) (k:=8) (n:=8) rfl rfl (by decide) (by decide)⟩
  exact array H ht (off:=emptyOff i) (k:=8) (n:=8) rfl (by unfold emptyOff; omega)
    (by decide) (by unfold emptyOff; omega)

def rearm (e : Env Reg L) (B : Nat → Nat → List L) (winner : Fin 32) : List (Entry L) :=
  exchange e 1354 (fun _ => 0) ::
    if winner = e.lane then [release 1358 (B 8 8) 49152,leave] else [leave]

include text in
private theorem done {r : Regs} (warp : r.lookup 43 = some 14) :
    Walk e (n+7) 2163 m r [leave] := by
  refine Go.sel (b':=[(43,14)]) ⟨warp,trivial⟩ ?_
  refine Go.alu (pc:=2163) (w:=1) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc:=2164) text rfl rfl rfl (by decide : 1 ≠ 0) ?_
  refine Go.alu (pc:=3318) (w:=12) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=3319) (w:=1) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc:=3320) text rfl rfl rfl (by decide : 1 ≠ 0) ?_
  exact exit text

variable (d : Drains e B) (pick : e.elected full = some winner)

include text d pick in
set_option maxRecDepth 16384 in
private theorem arm :
    Walk e (n+13) 1354 m [(1161,1032),(43,14)] (rearm e B winner) := by
  refine elect (pc:=1354) text rfl rfl pick ?_
  refine Go.alu (pc:=1355) text rfl rfl rfl rfl rfl ind_not ?_
  by_cases wins : winner = e.lane
  · rw [ite_eq_left wins]
    refine Go.past (pc:=1356) (w:=ind (winner ≠ e.lane)) text rfl rfl rfl (ind_zero (not_not.mpr wins)) ?_
    refine Go.alu (pc:=1357) (w:=49152) text rfl rfl rfl rfl rfl rfl ?_
    refine arrive (pc:=1358) text rfl rfl rfl d.full rfl rfl (by decide) fun _ => ?_
    refine Go.jump (pc:=1359) text rfl rfl ?_
    exact done text rfl
  · rw [ite_eq_right wins]
    refine Go.taken (pc:=1356) (w:=ind (winner ≠ e.lane)) text rfl rfl rfl (ind_ne.mpr wins) ?_
    exact done text rfl

def drain (e : Env Reg L) (B : Nat → Nat → List L) (winner : Fin 32) (j q : Nat) :=
  observe 1322 (B (emptyOff j) 8) (Phase.odd .parity (producer j)) ::
  observe 1331 (B (emptyOff (j+1)) 8) (Phase.odd .parity (producer (j+1))) ::
  observe 1340 (B (emptyOff (j+2)) 8) (Phase.odd .parity (producer (j+2))) ::
  observe 1349 (B (emptyOff (j+3)) 8) (Phase.odd .parity (producer (j+3))) ::
  observe 1351 (B 24 8) (Phase.odd .parity q) ::
  observe 1353 (B 8 8) (Phase.odd .parity q) :: rearm e B winner

private theorem address (i : Nat) {r : Regs} {a : Nat}
    (v : r.lookup a = some (1024 + emptyOff i)) :
    opd 0 r (.disp a 32 0) = some (1024 + emptyOff i) := by
  rw [opd,v]
  change some (ofInt 32 ((↑(1024 + emptyOff i : Nat) : Int) + 0)) = _
  rw [Int.add_zero, ofInt_nat (show 1024+emptyOff i < 2^32 by unfold emptyOff; omega)]

include text d pick in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2300000 in
theorem drain_path :
    Walk e (n+48) 1319 m (drainRegs (j%4) (producer j) q) (drain e B winner j q) := by
  refine Go.alu (pc:=1319) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=1320) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=1321) text rfl rfl rfl rfl rfl (empty_addr j) ?_
  refine wait (pc:=1322) text rfl rfl (address j rfl) (d.ring j) rfl ?_
  refine Go.alu (pc:=1323) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=1324) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=1325) text rfl rfl rfl rfl rfl (rotate j).1 ?_
  refine Go.alu (pc:=1326) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=1327) text rfl rfl rfl rfl rfl (rotate j).2.1 ?_
  refine Go.alu (pc:=1328) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=1329) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=1330) text rfl rfl rfl rfl rfl (empty_addr (j+1)) ?_
  refine wait (pc:=1331) text rfl rfl (address (j+1) rfl) (d.ring (j+1)) rfl ?_
  refine Go.alu (pc:=1332) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=1333) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=1334) text rfl rfl rfl rfl rfl (rotate (j+1)).1 ?_
  refine Go.alu (pc:=1335) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=1336) text rfl rfl rfl rfl rfl (rotate (j+1)).2.1 ?_
  refine Go.alu (pc:=1337) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=1338) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=1339) text rfl rfl rfl rfl rfl (empty_addr (j+2)) ?_
  refine wait (pc:=1340) text rfl rfl (address (j+2) rfl) (d.ring (j+2)) rfl ?_
  refine Go.alu (pc:=1341) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=1342) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=1343) text rfl rfl rfl rfl rfl (rotate (j+2)).1 ?_
  refine Go.alu (pc:=1344) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=1345) text rfl rfl rfl rfl rfl (rotate (j+2)).2.1 ?_
  refine Go.alu (pc:=1346) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=1347) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=1348) text rfl rfl rfl rfl rfl (empty_addr (j+3)) ?_
  refine wait (pc:=1349) text rfl rfl (address (j+3) rfl) (d.ring (j+3)) rfl ?_
  refine Go.alu (pc:=1350) text rfl rfl rfl rfl rfl rfl ?_
  refine wait (pc:=1351) text rfl rfl rfl d.empty rfl ?_
  refine Go.alu (pc:=1352) text rfl rfl rfl rfl rfl rfl ?_
  refine wait (pc:=1353) text rfl rfl rfl d.full rfl ?_
  exact Go.sel (b':=[(1161,1032),(43,14)]) ⟨rfl,rfl,trivial⟩ (arm text d pick)

#print axioms drain_path
end Lachesis.FA4SplitContext.Tile.Loader
