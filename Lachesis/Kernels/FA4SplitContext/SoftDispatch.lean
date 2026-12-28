import Kernels.FA4SplitContext.InitLaunch
import Kernels.FA4SplitContext.SoftInspect

/-! # From stream entry to the softmax dispatch

Warp zero initializes the pipeline, the other seven warps join both CTA
synchronizations, and all eight take the same path from PC 178. -/

namespace Lachesis.FA4SplitContext.Soft
set_option maxRecDepth 16384
set_option maxHeartbeats 1100000
open Front Flow Prepare Tile
open Dispatch (Location)

def boot (c : FA4SplitContext.Call) (tid x : Nat) : Regs :=
  (39,tid)::dispatched c tid x (tid/32)

def meets (tid : Nat) := if tid/32=0 then 21 else 5

theorem dispatch {L} {e : Env Reg L} {n m tid x : Nat} {c : FA4SplitContext.Call}
    {tail : List (Entry L)} (code : OfText e forward.line 5309 0) (hw : tid < 256)
    (next : Walk e n 2165 m (boot c tid x) tail) :
    Walk e (n+11) 178 m (initialized c tid x (tid/32)) tail := by
  have w : tid/32 < 8 := by omega
  refine Go.alu (w:=1) code rfl rfl rfl rfl rfl ?_ ?_
  · generalize tid/32 = r at w ⊢
    interval_cases r <;> rfl
  refine Go.taken code rfl rfl rfl (by decide : 1≠0) ?_
  refine Go.alu (w:=0) code rfl rfl rfl rfl rfl ?_ ?_
  · generalize tid/32 = r at w ⊢
    interval_cases r <;> rfl
  refine Go.past code rfl rfl rfl rfl ?_
  refine Go.alu (w:=0) code rfl rfl rfl rfl rfl ?_ ?_
  · generalize tid/32 = r at w ⊢
    interval_cases r <;> rfl
  refine Go.past code rfl rfl rfl rfl ?_
  refine Go.alu (w:=0) code rfl rfl rfl rfl rfl ?_ ?_
  · generalize tid/32 = r at w ⊢
    interval_cases r <;> rfl
  refine Go.past code rfl rfl rfl rfl ?_
  refine Go.jump code rfl rfl ?_
  refine Go.alu (w:=0) code rfl rfl rfl rfl rfl ?_ ?_
  · generalize tid/32 = r at w ⊢
    interval_cases r <;> rfl
  refine Go.past code rfl rfl rfl rfl ?_
  refine Go.sel ?_ next
  repeat' first | exact True.intro | refine And.intro rfl ?_

variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {n : Nat} {tail : List (Entry Location)}

theorem begin_walk (H : History c S p f a) (ht : t.1.val = 1) (hw : t.2.2.val < 256)
    (next : Walk (S.prog.env t) n 2165 (meets t.2.2.val) (boot c t.2.2.val t.2.1.val) tail) :
    Sim (S.prog.env t) (fun _ _ => True) (Prepare.script (S.prog.env t)) (n+191)
      (S.prog.env t).start (startup c f t (t.2.2.val/32) ++ tail) := by
  have code := Tile.text H ht
  have peers := (units H ht).1
  have lim : t.2.2.val/32 < 16 := by omega
  simp only [startup,firstSteps,List.cons_append,List.append_assoc]
  refine startAfter H ht ?_
  refine load_args H ht ?_
  refine identify code rfl lim ?_
  have route := dispatch code hw next
  by_cases zero : t.2.2.val/32 = 0
  · rw [if_pos zero]
    unfold meets at route
    rw [zero,if_pos rfl] at route
    have pick := chosen H ht
    rw [zero] at pick
    rw [zero]
    exact zero_init code (setupArea H ht) pick peers route
  rw [if_neg zero]
  unfold meets at route
  rw [if_neg zero] at route
  exact other_init code peers (by omega) lim (Go.mono route (by omega))

end Lachesis.FA4SplitContext.Soft
