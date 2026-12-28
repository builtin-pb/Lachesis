import Kernels.FA4SplitContext.CombineVector
import Kernels.FA4SplitContext.PrepareShuffle

/-! # The last useful split in the decoded text, C316–327

Use the same logs that the warp loaded at C302. The five full-mask
meetings fix the signed maximum without requiring agreement on the NaN
payloads in the adjacent floating-point computation.
-/

namespace Lachesis.FA4SplitContext.Combine
open Front Flow Prepare
open FA4Causal (negInf)
open Lachesis.Float (f32)

variable {L : Type} {e : Env Reg L} {n m W pc : Nat} {tail : List (Entry L)}
  {c : Call} {t sh d r h : Nat} {log : Nat → Nat}

def other (k i : Nat) := (shflSrc .bfly i k 31).1%32

theorem opposite : ∀ k ∈ [16,8,4,2,1], ∀ i < 32,
    shflSrc .bfly i k 31 = (other k i,true) := by decide +kernel

def testLog (v : Nat) := (AluOp.fsetp ⟨true,false,true,true⟩ f32 false 1).apply [v,negInf]

def votes (log : Nat → Nat) (i : Nat) :=
  AluOp.selp.apply [i,0xffffffff,testLog (log i)]

def higher (v : Nat → Nat) (k i : Nat) :=
  (AluOp.max 32 true).apply [v i,v (other k i)]

def lastSplit (log : Nat → Nat) :=
  higher (higher (higher (higher (higher (votes log) 16) 8) 4) 2) 1

def integerRounds (e : Env Reg L) (log : Nat → Nat) :=
  let v := votes log
  let a := higher v 16
  let b := higher a 8
  let c := higher b 4
  let d := higher c 2
  [exchange e 266 v,exchange e 268 a,exchange e 270 b,exchange e 272 c,exchange e 274 d]

theorem choices (pad : ∀ i < 32, d ≤ i → log i = negInf) :
    ∀ i < 32, votes log i = 0xffffffff ∨ votes log i = i ∧ i < d :=
  fun i hi => propose (pad i hi) ((gives_apply rfl).2 rfl) ((gives_apply rfl).2 rfl)

theorem greatest_vote (pad : ∀ i < 32, d ≤ i → log i = negInf) :
    Maxima (votes log) (lastSplit log) 1 := by
  have hu (i : Nat) (hi : i < 32) := (choices pad i hi).imp_right And.left
  unfold lastSplit
  exact last_max hu (v₁:=higher (votes log) 16)
    (v₂:=higher (higher (votes log) 16) 8)
    (v₃:=higher (higher (higher (votes log) 16) 8) 4)
    (v₄:=higher (higher (higher (higher (votes log) 16) 8) 4) 2)
    (fun _ _ => (gives_apply rfl).2 rfl) (fun _ _ => (gives_apply rfl).2 rfl)
    (fun _ _ => (gives_apply rfl).2 rfl) (fun _ _ => (gives_apply rfl).2 rfl)
    (fun _ _ => (gives_apply rfl).2 rfl)

theorem higher_lt (v : Nat → Nat) (k i : Nat) : higher v k i < 2^32 := by
  simp only [higher,AluOp.apply]
  split <;> exact Nat.mod_lt _ (by decide)

variable (code : OfText e combine.line 567 W)
include code

theorem cross {k x p val : Nat} {a : Src Reg} {b : Regs}
    (values : Nat → Nat) (hk : k ∈ [16,8,4,2,1])
    (hp : Nat.blt pc 567 = true)
    (hc : combine.line pc = (none,.shfl .bfly x p a (.imm k) (.imm 31) (.imm full)))
    (operand : opd W b a = some val) (offer : val = values e.lane) (bound : val < 2^32)
    (next : Walk e n (pc+1) (m+1) ((p,1)::(x,values (other k e.lane))::b) tail) :
    Walk e (n+1) pc m b (exchange e pc values :: tail) :=
  shuffle code values hp hc operand ((Nat.mod_eq_of_lt bound).trans offer)
    (opposite k hk _ e.lane.isLt) (Nat.mod_lt _ (by decide)) next

def logs_loaded (c : Call) (t sh r h value : Nat) : Regs :=
  (229,value)::(228,sh+4*slot (8*(t%32)+t/32))::working c t sh r h

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 6000 in
theorem choose_last (lane : e.lane.val = t%32)
    (pad : ∀ i < 32, d ≤ i → log i = negInf) (top : Nat)
    (next : Walk e n 276 (m+5)
      ((264,lastSplit log e.lane)::(247,top)::logs_loaded c t sh r h (log e.lane)) tail) :
    Walk e (n+12) 264 m ((247,top)::logs_loaded c t sh r h (log e.lane))
      (integerRounds e log ++ tail) := by
  let j := e.lane.val
  let v := votes log
  let a := higher v 16
  let b := higher a 8
  let u := higher b 4
  let w := higher u 2
  have small : v j < 2^32 := by
    have := choices pad j e.lane.isLt
    have sj : j < 32 := e.lane.isLt
    unfold v
    omega
  refine Go.alu (ns:=[log j,negInf]) (w:=testLog (log j)) code rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (ns:=[j,0xffffffff,testLog (log j)]) (w:=v j) code rfl rfl ?_ rfl rfl rfl ?_
  · unfold j; rw [lane]; rfl
  refine cross (pc:=266) (k:=16) (val:=v j) code v (by decide) rfl rfl rfl rfl small ?_
  refine Go.alu (ns:=[v j,v (other 16 j)]) (w:=a j) code rfl rfl rfl rfl rfl rfl ?_
  refine cross (pc:=268) (k:=8) (val:=a j) code a (by decide) rfl rfl rfl rfl (higher_lt ..) ?_
  refine Go.alu (ns:=[a j,a (other 8 j)]) (w:=b j) code rfl rfl rfl rfl rfl rfl ?_
  refine cross (pc:=270) (k:=4) (val:=b j) code b (by decide) rfl rfl rfl rfl (higher_lt ..) ?_
  refine Go.alu (ns:=[b j,b (other 4 j)]) (w:=u j) code rfl rfl rfl rfl rfl rfl ?_
  refine cross (pc:=272) (k:=2) (val:=u j) code u (by decide) rfl rfl rfl rfl (higher_lt ..) ?_
  refine Go.alu (ns:=[u j,u (other 2 j)]) (w:=w j) code rfl rfl rfl rfl rfl rfl ?_
  refine cross (pc:=274) (k:=1) (val:=w j) code w (by decide) rfl rfl rfl rfl (higher_lt ..) ?_
  refine Go.alu (ns:=[w j,w (other 1 j)]) (w:=lastSplit log j) code rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel ?_ next
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end Lachesis.FA4SplitContext.Combine
