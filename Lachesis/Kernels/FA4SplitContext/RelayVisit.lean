import Kernels.FA4SplitContext.RelayDecode
import Kernels.FA4SplitContext.PreparePath

/-! # Complete warp 13 path from stream start -/
namespace Lachesis.FA4SplitContext.Tile.Relay
open Front Lachesis.Flow Prepare
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  (H : History c S p f a) (ht : t.1.val = 1) (warp : t.2.2.val/32 = 13)

noncomputable def setup (c : FA4SplitContext.Call) (p f : Launched) (t : S.Thread) :=
  opening c f t ++ scan (S.prog.env t) c (words c p.ℓ) (params t)

noncomputable def active (c : FA4SplitContext.Call) (p f : Launched) (t : S.Thread) (b : Nat) :=
  setup c p f t ++ (choices (S.prog.env t) c (params t) b ++ stop (shared t.2.1.val) c.batch)

include H ht warp

theorem start {n : Nat} {tail : List (Entry (Option Nat × Loc))}
    (next : Walk (S.prog.env t) n 243 13 (endsAt c (S.prog.env t).lane t.2.1.val .relay) tail) :
    Sim (S.prog.env t) (fun _ _ => True) (script (S.prog.env t)) (n+133)
      (S.prog.env t).start (setup c p f t ++ tail) := by
  rw [setup,List.append_assoc]
  refine dispatch H ht warp ?_
  have id : t.2.2.val = 416+(S.prog.env t).lane.val := by rw [lane]; omega
  rw [id]
  exact scans (text H ht) H.contract (layout H ht) next

theorem idle_warp (ended : c.tickets c.batch ≤ t.2.1.val) :
    Sim (S.prog.env t) (fun _ _ => True) (script (S.prog.env t)) 160
      (S.prog.env t).start (setup c p f t ++ [leave]) := by
  refine start H ht warp ?_
  refine idle (text H ht) H.contract (limits H ht).1 ended ?_
  exact finish (n:=0) (text H ht)

theorem active_warp {b : Nat}
    (hb : b < c.batch) (lo : c.tickets b ≤ t.2.1.val) (hi : t.2.1.val < c.tickets (b+1)) :
    Sim (S.prog.env t) (fun _ _ => True) (script (S.prog.env t)) 199
      (S.prog.env t).start (active c p f t b) := by
  refine start H ht warp ?_
  refine select (text H ht) H.contract (layout H ht) hb lo hi ?_
  refine divide (text H ht) H.contract hb lo hi ?_
  exact read_stop (n:=0) (text H ht) H.contract (mail H ht)

#print axioms idle_warp
#print axioms active_warp
end Lachesis.FA4SplitContext.Tile.Relay
