import Kernels.FA4SplitContext.SoftBank
import Kernels.FA4Causal.Slim

/-! # Trip count and parity at both edges of the softmax loop -/

namespace Lachesis.FA4SplitContext.Soft
set_option maxRecDepth 16384
set_option maxHeartbeats 900000
open Front Flow Prepare Partial
open FA4Causal (flip_)
open Corr.Fix (Block)

variable {c : FA4SplitContext.Call} {p f a : Launched}
  {m n i j k top sum tid rem : Nat} {B : Block c}
  {L : Type} {e : Env Reg L} {tail : List (Entry L)}

def edge (rem : Nat) := if rem = 0 then 3305 else 2965

def after (B : Block c) (tid i k j top sum rem : Nat) :=
  if rem = 0 then exit c tid i (k+j+1) top sum else advance B tid i k j top sum

variable (code : OfText e forward.line 5309 0) (H : Host c p f a)
include code H

theorem first_edge (count : 1+rem=size B)
    (next : Walk e n (edge rem) m (after B tid i k 0 top sum rem) tail) :
    Walk e (n+6) 2959 m ((2538,sum)::(2185,top)::first B tid i k) tail := by
  have room := extent B H
  have hi : high c B.b B.s ≤ 1024 := (H.block_bounds B.hb B.hs).2.2.2.2.2.2.1
  have run := (Partial.limits H B.hb B.hs).1
  have diff : (AluOp.sub 32).apply [high c B.b B.s - 1,low c B.b B.s] = size B-1 := by
    rw [a_sub_nat (by omega) (by omega)]
    unfold size; omega
  refine Go.alu (w:=size B-1) code rfl rfl rfl rfl rfl diff ?_
  refine Go.alu (w:=(k+1)%2) code rfl rfl rfl rfl rfl (flip_ k) ?_
  refine Go.alu (w:=ind (rem=0)) code rfl rfl rfl rfl rfl
    (by rw [a_lts,toInt_small (by omega),toInt_small (by decide)]
        unfold ind; split <;> split <;> omega) ?_
  unfold edge after at next
  by_cases hz : rem=0
  · rw [if_pos hz,if_pos hz] at next
    refine Go.taken code rfl rfl rfl (ind_ne.mpr hz) ?_
    refine Go.sel ?_ (Go.mono next (by omega))
    repeat' first | exact True.intro | refine And.intro rfl ?_
  rw [if_neg hz,if_neg hz] at next
  refine Go.past code rfl rfl rfl (ind_zero hz) ?_
  refine Go.alu (w:=0) code rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (w:=top) code rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel ?_ next
  repeat' first | exact True.intro | refine And.intro rfl ?_

theorem back_edge (count : j+2+rem=size B)
    (next : Walk e n (edge rem) m (after B tid i k (j+1) top sum rem) tail) :
    Walk e (n+6) 3299 m ((2538,sum)::(2185,top)::rest B tid i k j) tail := by
  have room := extent B H
  refine Go.alu (w:=(i+(k+(j+1)+1))%2) code rfl rfl rfl rfl rfl
    (flip_ (i+(k+j+1))) ?_
  refine Go.alu (w:=j+1) code rfl rfl rfl rfl rfl (by rw [a_add]; omega) ?_
  refine Go.alu (w:=(k+(j+1)+1)%2) code rfl rfl rfl rfl rfl (flip_ (k+j+1)) ?_
  refine Go.alu (w:=ind (rem≠0)) code rfl rfl rfl rfl rfl
    (by rw [a_ne]; unfold ind; split <;> split <;> omega) ?_
  refine Go.alu (w:=top) code rfl rfl rfl rfl rfl rfl ?_
  unfold edge after at next
  by_cases hz : rem=0
  · rw [if_pos hz,if_pos hz] at next
    refine Go.past code rfl rfl rfl (ind_zero (not_not.mpr hz)) ?_
    refine Go.sel ?_ next
    repeat' first | exact True.intro | refine And.intro rfl ?_
  rw [if_neg hz,if_neg hz] at next
  refine Go.taken code rfl rfl rfl (ind_ne.mpr hz) ?_
  refine Go.sel ?_ next
  repeat' first | exact True.intro | refine And.intro rfl ?_

end Lachesis.FA4SplitContext.Soft
