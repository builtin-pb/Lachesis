import Kernels.FA4SplitContext.RelayStart
import Kernels.FA4SplitContext.TileInitial
import Kernels.FA4SplitContext.TileSync

/-! # Warp 13 scans the same cumulative queue ends -/

namespace Lachesis.FA4SplitContext.Tile.Relay
open Front Lachesis.Flow Prepare

def scan (e : Env Reg L) (c : FA4SplitContext.Call) (M : Buffer → Nat → List L) (A : Nat → List L) :=
  read 188 (A 17) c.batch ::
    (loads e M .relay c 0 ++ read 220 (A 16) 16 :: rounds e 222 4 (c.contribution 0))

variable {L : Type} {e : Env Nat L} {n m x : Nat} {tail : List (Entry L)}
  {M : Buffer → Nat → List L} {A : Nat → List L}
  {c : FA4SplitContext.Call} {p f a : Launched}
  (text : OfText e forward.line 5309 0) (H : Host c p f a) (G : Layout e c M A)

include text H G

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 16384 in
theorem scans
    (next : Walk e n 243 (m+7) (endsAt c e.lane x .relay) tail) :
    Walk e (n+55) 188 m (initialized c (416+e.lane.val) x 13) (scan e c M A ++ tail) := by
  have lane := e.lane.isLt
  have l : (416 + e.lane.val)%32 = e.lane.val := by omega
  have B := H.batch_le
  have active : (e.lane.val ≠ 31 ∧ e.lane.val < c.batch) ↔ e.lane.val < c.batch := by omega
  simp only [scan,List.cons_append,List.append_assoc]
  refine get (pc:=188) (v:=c.batch) text rfl rfl rfl (G.args 17 (by simp)) (by omega) ?_
  refine Go.alu (pc:=189) (w:=x) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=190) text rfl rfl rfl rfl rfl (a_mov ((416+e.lane.val)%32)) ?_
  rw [l]
  refine Go.alu (pc:=191) (w:=ind (e.lane.val < c.batch)) text rfl rfl rfl rfl rfl
    (by rw [a_lts,toInt_small (by omega),toInt_small (by omega)]; simp only [Int.ofNat_lt]) ?_
  refine Go.alu (pc:=192) (w:=ind (e.lane.val ≠ 31)) text rfl rfl rfl rfl rfl
    (by rw [a_ne,Nat.mod_eq_of_lt (show e.lane.val < 2^32 by omega)]; rfl) ?_
  refine Go.alu (pc:=193) (w:=ind (e.lane.val < c.batch)) text rfl rfl rfl rfl rfl
    (by rw [ind_and]; simp only [active]) ?_
  refine Go.sel (b':=(151,ind (0+e.lane.val < c.batch))::(148,0+e.lane.val)::frame .relay c e.lane 0 x) ?_ ?_
  · rw [Nat.zero_add]
    repeat' first | exact True.intro | refine And.intro rfl ?_
  refine inputs (x:=x) text H G (Nat.zero_le _) .relay (fun _ => rfl) ?_
  exact initial_rounds text H G .relay (by decide) next

#print axioms scans
end Lachesis.FA4SplitContext.Tile.Relay
