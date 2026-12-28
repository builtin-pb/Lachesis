import Kernels.FA4SplitContext.CorrStage
import Kernels.FA4SplitContext.TileRegion
import Kernels.FA4SplitContext.TileSetup

/-! # Each consumed factor frees one operand and the preceding MMA slot -/
namespace Lachesis.FA4SplitContext.Corr.Fix
open Front Flow Prepare Tile
variable {S : Launches} {t : S.Thread} {m n i b q h s : Nat}
  {tail : List (Entry (Option Nat × Loc))} {c : FA4SplitContext.Call} {p f a : Launched}
  (H : History c S p f a) (ht : t.1.val = 1)

def signal (x u : Nat) :=
  [release (3794+232*u) (Tile.shared x (112+8*u) 8),
   release (3795+232*u) (Tile.shared x (216-8*u) 8)]

include H ht in
set_option maxRecDepth 8192 in
theorem signal_walk (u : Nat) (unit : u = 0 ∨ u = 1)
    (next : Walk (S.prog.env t) n (3796+232*u) m
      (running i c t.2.2.val t.2.1.val b q h s) tail) :
    Walk (S.prog.env t) (n+3) (3793+232*u) m
      (running i c t.2.2.val t.2.1.val b q h s) (signal t.2.1.val u ++ tail) := by
  have first := array H ht (k:=8) (n:=8) (off:=112+8*u) (by decide) (by omega) (by decide) (by omega)
  have second := array H ht (k:=8) (n:=8) (off:=216-8*u) (by decide) (by omega) (by decide) (by omega)
  have live := running_low (c:=c) (i:=i) (tid:=t.2.2.val) (x:=t.2.1.val) (b:=b) (q:=q) (h:=h) (s:=s)
  have code := Tile.text H ht
  rcases unit with rfl|rfl
  all_goals
    refine Go.alu (w:=1) code rfl rfl rfl rfl rfl rfl ?_
    refine arrive code rfl rfl rfl first rfl rfl (by decide) fun _ => ?_
    refine arrive code rfl rfl rfl second rfl rfl (by decide) fun _ => ?_
    exact trim 3 live rfl rfl next

def one (t : S.Thread) (F : Nat → Factors) (u : Nat) :=
  stage (S.prog.env t) (Tile.shared t.2.1.val) t.2.1.val t.2.2.val u (F u) ++ signal t.2.1.val u

def series (t : S.Thread) (F : Nat → Nat → Factors) :
    Nat → List (Entry (Option Nat × Loc))
  | 0 => []
  | j+1 => one t (F j) 0 ++ (one t (F j) 1 ++ series t F j)

def post (F : Nat → Nat → Factors) : Nat → Nat → Nat
  | 0, m => m
  | j+1, m => post F j (m + (F j 0).meets 0 + (F j 1).meets 1)

include H ht in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem repeat_walk (F : Nat → Nat → Factors) (lt : i < 1024)
    (next : Walk (S.prog.env t) n 4031 (post F i m) (base c t.2.2.val t.2.1.val b q h s) tail) :
    Walk (S.prog.env t) (n+467*i) (loopPC i) m (run i (base c t.2.2.val t.2.1.val b q h s))
      (series t F i ++ tail) := by
  have mem (u : Nat) (unit : u = 0 ∨ u = 1) :=
    array H ht (k:=4) (n:=4) (off:=shift t.2.2.val u)
      (by decide) (by unfold shift; omega) (by decide) (by unfold shift; omega)
  have code := Tile.text H ht
  have peers := (units H ht).1
  have bound := (limits H ht).2
  induction i generalizing m with
  | zero => exact next
  | succ j ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,series]
    simp only [one,List.append_assoc]
    refine adjust (i:=j) ht code bound peers 0 (.inl rfl) (F j 0) (mem 0 (.inl rfl)) ?_
    refine signal_walk H ht 0 (.inl rfl) ?_
    refine adjust ht code bound peers 1 (.inr rfl) (F j 1) (mem 1 (.inr rfl)) ?_
    refine signal_walk H ht 1 (.inr rfl) ?_
    refine advance code (base_low.grow (by decide)) lt ?_
    exact ih (by omega) next

end Lachesis.FA4SplitContext.Corr.Fix

#print axioms Lachesis.FA4SplitContext.Corr.Fix.repeat_walk
