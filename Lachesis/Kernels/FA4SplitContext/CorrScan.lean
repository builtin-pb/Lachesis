import Kernels.FA4SplitContext.TileInitial
import Kernels.FA4SplitContext.TileSetup
import Kernels.FA4SplitContext.TileWait
import Kernels.FA4SplitContext.CorrBarrier

/-! # Joining allocation, supplying empty accumulators, then scanning -/
namespace Lachesis.FA4SplitContext.Corr.Fix
open Front Flow Prepare Tile

variable {L : Type} {e : Env Nat L} {n m x tid : Nat} {tail : List (Entry L)}
  {M : Buffer → Nat → List L} {A : Nat → List L} {B : Nat → Nat → List L}
  {c : FA4SplitContext.Call} {p f a : Launched} {w : L}
  (text : OfText e forward.line 5309 0) (H : Host c p f a) (G : Layout e c M A)

def scan (e : Env Reg L) (c : FA4SplitContext.Call) (tid : Nat) (w : L)
    (M : Buffer → Nat → List L) (A : Nat → List L) (B : Nat → Nat → List L) :=
  read 3321 (A 17) c.batch :: adjust e 3322 w :: Prepare.named e 3323 2 416 true ::
    release 3325 (B 112 8) :: release 3326 (B 120 8) ::
    (loads e M (.correction tid) c 0 ++ read 3358 (A 16) 16 :: Tile.rounds e 3360 4 (c.contribution 0))

include text H G in
set_option maxHeartbeats 1700000 in
set_option maxRecDepth 16384 in
theorem initial (lane : e.lane.val = tid%32) (word : e.wg = some w)
    (peers : e.peers full = 32)
    (mem₀ : e.mbar (.sp .shared) 1136 = some (B 112 8))
    (mem₁ : e.mbar (.sp .shared) 1144 = some (B 120 8))
    (next : Walk e n 3381 (m+9) (endsAt c e.lane x (.correction tid)) tail) :
    Walk e (n+60) 3321 m (dispatched c tid x (tid/32)) (scan e c tid w M A B ++ tail) := by
  have l := e.lane.isLt
  have b := H.batch_le
  have active : (e.lane.val ≠ 31 ∧ e.lane.val < c.batch) ↔ e.lane.val < c.batch := by omega
  simp only [scan,List.cons_append,List.append_assoc]
  refine get (pc:=3321) (v:=c.batch) text rfl rfl rfl (G.args 17 (by simp)) (by omega) ?_
  refine setmax text rfl rfl word ?_
  refine syncNamed text peers 2 416 true rfl rfl rfl (by decide) ?_
  refine Go.alu (w:=1) text rfl rfl rfl rfl rfl rfl ?_
  refine arrive text rfl rfl rfl mem₀ rfl rfl (by decide) fun v₀ => ?_
  refine arrive text rfl rfl rfl mem₁ rfl rfl (by decide) fun v₁ => ?_
  refine Go.alu (w:=x) text rfl rfl rfl rfl rfl (a_mov x) ?_
  refine Go.alu (w:=e.lane) text rfl rfl rfl rfl rfl (by rw [lane]; rfl) ?_
  refine Go.alu (w:=ind (e.lane.val < c.batch)) text rfl rfl rfl rfl rfl
    (by rw [a_lts,toInt_small (by omega),toInt_small (by omega)]; simp only [Int.ofNat_lt]) ?_
  refine Go.alu (w:=ind (e.lane.val ≠ 31)) text rfl rfl rfl rfl rfl
    (by rw [a_ne,Nat.mod_eq_of_lt (show e.lane.val < 2^32 by omega)]; rfl) ?_
  refine Go.alu (w:=ind (e.lane.val < c.batch)) text rfl rfl rfl rfl rfl
    (by rw [ind_and]; simp only [active]) ?_
  refine Go.sel (b':=(2991,ind (0+e.lane.val < c.batch))::(2988,0+e.lane.val)::
    frame (.correction tid) c e.lane 0 x) ?_ ?_
  · rw [Nat.zero_add]
    repeat' first | exact True.intro | refine And.intro rfl ?_
  refine inputs (x:=x) text H G (Nat.zero_le _) (.correction tid) (fun _ => rfl) ?_
  exact initial_rounds text H G (.correction tid) (by simp) next

end Lachesis.FA4SplitContext.Corr.Fix

#print axioms Lachesis.FA4SplitContext.Corr.Fix.initial
