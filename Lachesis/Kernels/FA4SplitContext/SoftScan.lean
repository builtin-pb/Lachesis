import Kernels.FA4SplitContext.SoftDispatch
import Kernels.FA4SplitContext.TileInitial

/-! # Joining allocation and scanning the batch from lane-local parameters -/

namespace Lachesis.FA4SplitContext.Soft
set_option maxRecDepth 16384
set_option maxHeartbeats 1200000
open Front Flow Prepare Tile
open Dispatch (Location)

variable {L : Type} {e : Env Reg L} {n m tid x : Nat} {tail : List (Entry L)}
  {c : FA4SplitContext.Call} {p f a : Launched} {w : L}
  {M : Buffer → Nat → List L} {A : Nat → List L}

def scan (e : Env Reg L) (c : FA4SplitContext.Call) (tid : Nat) (w : L)
    (M : Buffer → Nat → List L) (A : Nat → List L) :=
  read 2165 (A 17) c.batch :: adjust e 2166 w :: named e 2167 2 416 true ::
    (loads e M (.soft tid) c 0 ++ read 2206 (A 16) 16 :: Tile.rounds e 2208 4 (c.contribution 0))

theorem initial (text : OfText e forward.line 5309 0) (H : Host c p f a) (G : Tile.Layout e c M A)
    (hw : tid < 256) (lane : e.lane.val = tid%32) (word : e.wg = some w)
    (peers : e.peers full = 32)
    (next : Walk e n 2229 (m+9) (endsAt c e.lane x (.soft tid)) tail) :
    Walk e (n+64) 2165 m (boot c tid x) (scan e c tid w M A ++ tail) := by
  have l := e.lane.isLt
  have b := H.batch_le
  have active : (e.lane.val ≠ 31 ∧ e.lane.val < c.batch) ↔ e.lane.val < c.batch := by omega
  obtain ⟨index,firstAddr,secondAddr,_⟩ := addresses hw
  simp only [scan,List.cons_append,List.append_assoc]
  refine get (v:=c.batch) text rfl rfl rfl (G.args 17 (by simp)) (by omega) ?_
  refine setmax text rfl rfl word ?_
  refine syncNamed text peers 2 416 true rfl rfl rfl (by decide) ?_
  refine Go.alu (w:=upper tid) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (w:=stage tid) text rfl rfl rfl rfl rfl index ?_
  refine Go.alu (w:=rowBase tid) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (w:=laneBase tid) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (w:=addr tid 0) text rfl rfl rfl rfl rfl firstAddr ?_
  refine Go.alu (w:=addr tid 32) text rfl rfl rfl rfl rfl secondAddr ?_
  refine Go.alu (w:=x) text rfl rfl rfl rfl rfl (a_mov x) ?_
  refine Go.alu (w:=e.lane) text rfl rfl rfl rfl rfl (by rw [lane]; rfl) ?_
  refine Go.alu (w:=ind (e.lane.val < c.batch)) text rfl rfl rfl rfl rfl
    (by rw [a_lts,toInt_small (by omega),toInt_small (by omega)]; simp only [Int.ofNat_lt]) ?_
  refine Go.alu (w:=ind (e.lane.val ≠ 31)) text rfl rfl rfl rfl rfl
    (by rw [a_ne,Nat.mod_eq_of_lt (show e.lane.val < 2^32 by omega)]; rfl) ?_
  refine Go.alu (w:=ind (e.lane.val < c.batch)) text rfl rfl rfl rfl rfl
    (by rw [ind_and]; simp only [active]) ?_
  refine Go.sel (b':=(1676,ind (0+e.lane.val < c.batch))::(1673,0+e.lane.val)::
    frame (.soft tid) c e.lane 0 x) ?_ ?_
  · rw [Nat.zero_add]
    repeat' first | exact True.intro | refine And.intro rfl ?_
  refine inputs (x:=x) text H G (Nat.zero_le _) (.soft tid) (fun _ => rfl) ?_
  exact initial_rounds text H G (.soft tid) (by simp) next

end Lachesis.FA4SplitContext.Soft
