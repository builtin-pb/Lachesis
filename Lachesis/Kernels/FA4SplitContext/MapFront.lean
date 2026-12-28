import Kernels.FA4SplitContext.MapDrain
import Kernels.FA4SplitContext.MapDecode
import Kernels.FA4SplitContext.PreparePath

/-! # The loader's ticket decision from stream start

Idle blocks run through all six waits and leave. A live block reaches
PC 962 with the actual count packed above the split index. -/
namespace Lachesis.FA4SplitContext.Tile.Loader
open Front Lachesis.Flow Prepare

variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  (H : History c S p f a) (ht : t.1.val = 1) (warp : t.2.2.val/32 = 14)

noncomputable def opening (c : FA4SplitContext.Call) (p f : Launched) (t : S.Thread) :=
  loaderStart c p f t ++ loader_scan (S.prog.env t) c (words c p.ℓ) (params t)

noncomputable def resting (c : FA4SplitContext.Call) (p f : Launched) (t : S.Thread) :=
  opening c p f t ++ read 835 (params t 17) c.batch :: read 898 (params t 17) c.batch ::
    drain (S.prog.env t) (shared t.2.1.val)
      (Fin.ofNat 32 (f.ℓ.leader t.2.1.val (t.2.2.val / 32) full)) 0 1

noncomputable def working (c : FA4SplitContext.Call) (p f : Launched) (t : S.Thread) (b : Nat) :=
  opening c p f t ++ choices (S.prog.env t) c (params t) b

include H ht warp

theorem scan {n : Nat} {tail : List (Entry (Option Nat × Loc))}
    (next : Walk (S.prog.env t) n 829 15 (endsAt c (S.prog.env t).lane t.2.1.val .loader) tail) :
    Sim (S.prog.env t) (fun _ _ => True) (script (S.prog.env t)) (n+160)
      (S.prog.env t).start (opening c p f t ++ tail) := by
  simp only [opening,List.append_assoc]
  refine loader_enter H ht warp ?_
  have id : t.2.2.val = 448+(S.prog.env t).lane.val := by rw [lane]; omega
  rw [id]
  exact scan_loader (text H ht) H.contract (layout H ht) next

theorem idle_loader (ended : c.tickets c.batch ≤ t.2.1.val) :
    Sim (S.prog.env t) (fun _ _ => True) (script (S.prog.env t)) 239
      (S.prog.env t).start (resting c p f t) := by
  refine scan H ht warp ?_
  refine idle (text H ht) H.contract (layout H ht) (limits H ht).1 ended ?_
  exact drain_path (n:=0) (j:=0) (q:=1) (text H ht) (drains H ht) (chosen H ht)

theorem live_loader {b n : Nat} {tail : List (Entry (Option Nat × Loc))}
    (hb : b < c.batch) (lo : c.tickets b ≤ t.2.1.val) (hi : t.2.1.val < c.tickets (b+1))
    (next : Walk (S.prog.env t) n 962 (16+(if b = 0 then 0 else 1)+2)
      (admitted c (S.prog.env t).lane t.2.1.val b) tail) :
    Sim (S.prog.env t) (fun _ _ => True) (script (S.prog.env t)) (n+228)
      (S.prog.env t).start (working c p f t b ++ tail) := by
  rw [working,List.append_assoc]
  refine scan H ht warp ?_
  refine select (text H ht) H.contract (layout H ht) hb lo hi ?_
  exact accept (text H ht) H.contract hb lo hi next

#print axioms idle_loader
#print axioms live_loader
end Lachesis.FA4SplitContext.Tile.Loader
