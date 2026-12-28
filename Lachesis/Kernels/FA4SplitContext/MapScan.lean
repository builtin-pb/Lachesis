import Kernels.FA4SplitContext.MapLaunch
import Kernels.FA4SplitContext.TileSync

/-! # The loader's barrier, CTA fence and ticket scan at F916–974 -/

namespace Lachesis.FA4SplitContext.Tile
open Front Lachesis.Flow Prepare

def loader_scan (e : Env Reg L) (c : FA4SplitContext.Call) (M : Buffer → Nat → List L) (A : Nat → List L) :=
  read 773 (A 17) c.batch :: warpSync e 774 :: fenceAt 775 (.thread .acqRel .cta) ::
    (loads e M .loader c 0 ++ read 806 (A 16) 16 :: rounds e 808 4 (c.contribution 0))

variable {L : Type} {e : Env Nat L} {n m x : Nat} {tail : List (Entry L)}
  {M : Buffer → Nat → List L} {A : Nat → List L}
  {c : FA4SplitContext.Call} {p f a : Launched}
  (text : OfText e forward.line 5309 0) (H : Host c p f a) (G : Layout e c M A)

include text H G

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 16384 in
theorem scan_loader
    (next : Walk e n 829 (m+8) (endsAt c e.lane x .loader) tail) :
    Walk e (n+56) 773 m (workspaceRegs c (448+e.lane.val) x) (loader_scan e c M A ++ tail) := by
  have lane := e.lane.isLt
  have l : (448 + e.lane.val)%32 = e.lane.val := by omega
  have B := H.batch_le
  have active : (e.lane.val ≠ 31 ∧ e.lane.val < c.batch) ↔ e.lane.val < c.batch := by omega
  simp only [loader_scan,List.cons_append,List.append_assoc]
  refine get (pc:=773) (v:=c.batch) text rfl rfl rfl (G.args 17 (by simp)) (by omega) ?_
  refine warp_bar (pc:=774) text rfl rfl ?_
  refine plain_fence (pc:=775) text rfl rfl ?_
  refine Go.alu (pc:=776) text rfl rfl rfl rfl rfl (a_mov ((448+e.lane.val)%32)) ?_
  rw [l]
  refine Go.alu (pc:=777) (w:=ind (e.lane.val < c.batch)) text rfl rfl rfl rfl rfl
    (by rw [a_lts,toInt_small (by omega),toInt_small (by omega)]; simp only [Int.ofNat_lt]) ?_
  refine Go.alu (pc:=778) (w:=ind (e.lane.val ≠ 31)) text rfl rfl rfl rfl rfl
    (by rw [a_ne,Nat.mod_eq_of_lt (show e.lane.val < 2^32 by omega)]; rfl) ?_
  refine Go.alu (pc:=779) (w:=ind (e.lane.val < c.batch)) text rfl rfl rfl rfl rfl
    (by rw [ind_and]; simp only [active]) ?_
  refine Go.sel (b':=(675,ind (0+e.lane.val < c.batch))::(672,0+e.lane.val)::frame .loader c e.lane 0 x) ?_ ?_
  · rw [Nat.zero_add]
    repeat' first | exact True.intro | refine And.intro rfl ?_
  refine inputs (x:=x) text H G (Nat.zero_le _) .loader (fun _ => rfl) ?_
  exact initial_rounds text H G .loader (by decide) next

#print axioms scan_loader
end Lachesis.FA4SplitContext.Tile
