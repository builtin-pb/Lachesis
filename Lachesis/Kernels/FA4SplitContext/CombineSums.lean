import Kernels.FA4SplitContext.CombineWeight

/-! # The floating-point sums and the two normalizers

Each add receives its shuffled operand first. Four output columns use
one shared multiplier. Lane zero will commit the log of the mass to
global memory independently of which vector steps turn out to be live.
-/

namespace Lachesis.FA4SplitContext.Combine
open Front Flow Prepare
open FA4Causal (G oneW)
open Lachesis.Float (f32)

variable {L : Type} {e : Env Reg L} {n m W : Nat} {tail : List (Entry L)}
  {c : Call} {t sh r h live top start wt : Nat} {log : Nat → Nat}
  {v u : Nat → Nat → Nat}

def subtotal (wt : Nat) (u : Nat → Nat → Nat) (j : Nat) (ks : List Nat) : Nat → Prop :=
  ks.foldl (fun P k y => ∃ x, P x ∧ G .add [u k (other k j),x] y)
    (fun x => G .add [wt,0] x)

def total (log : Nat → Nat) (v u : Nat → Nat → Nat) (j : Nat) (ks : List Nat) (z : Nat) :=
  ∃ top wt, peak log v j [8,4,2,1] top ∧ Scaled (log j) top wt ∧ subtotal wt u j ks z

def sumRounds (e : Env Reg L) (log : Nat → Nat) (v u : Nat → Nat → Nat) :=
  let ok := total log v u e.lane
  [options e 283 (ok []) (u 16),options e 285 (ok [16]) (u 8),
   options e 287 (ok [16,8]) (u 4),options e 289 (ok [16,8,4]) (u 2),
   options e 291 (ok [16,8,4,2]) (u 1)]

def Result (log : Nat → Nat) (v u : Nat → Nat → Nat) (j l w : Nat) : Prop :=
  ∃ top wt s z p a b, peak log v j [8,4,2,1] top ∧ Scaled (log j) top wt ∧
    subtotal wt u j [16,8,4,2,1] s ∧ Float.Holds .lg2 true [s] z ∧
    G .fma [z,0x3f317218,top] l ∧
    (AluOp.fsetp ⟨false,true,false,true⟩ f32 false 1).gives [s,0] p ∧
    G .div [oneW,s] a ∧ AluOp.selp.gives [0,a,p] b ∧ G .mul [wt,b] w

variable (code : OfText e combine.line 567 W)
include code

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8000 in
theorem normalize {s : Nat} (peak' : peak log v e.lane [8,4,2,1] top)
    (scaled : Scaled (log e.lane) top wt) (sum : subtotal wt u e.lane [16,8,4,2,1] s)
    (next : ∀ l w, Result log v u e.lane l w →
      Walk e n 299 m ((292,w)::(288,l)::(264,live)::logs_loaded c t sh r h (log e.lane)) tail) :
    Walk e (n+6) 293 m ((286,s)::(270,wt)::(264,live)::(247,top)::
      logs_loaded c t sh r h (log e.lane)) tail := by
  refine approx (pc:=293) (v:=s) code rfl rfl rfl rfl ?_
  intro z lg
  refine Go.any (ns:=[z,0x3f317218,top]) code rfl rfl rfl rfl (AluOp.exists_gives_f32 ..) ?_
  intro l lg'
  refine Go.any (ns:=[s,0]) code rfl rfl rfl rfl ⟨_,(gives_apply rfl).2 rfl⟩ ?_
  intro p test
  refine Go.any (ns:=[oneW,s]) code rfl rfl rfl rfl (AluOp.exists_gives_f32 ..) ?_
  intro a recip
  refine Go.any (ns:=[0,a,p]) code rfl rfl rfl rfl ⟨_,(gives_apply rfl).2 rfl⟩ ?_
  intro b sel
  refine Go.any (ns:=[wt,b]) code rfl rfl rfl rfl (AluOp.exists_gives_f32 ..) ?_
  intro w mul
  refine Go.sel ?_ (next l w ⟨top,wt,s,z,p,a,b,peak',scaled,sum,lg,lg',test,recip,sel,mul⟩)
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 8000 in
theorem sum_weights (peak' : peak log v e.lane [8,4,2,1] top)
    (scaled : Scaled (log e.lane) top wt) (init : G .add [wt,0] start) (u : Nat → Nat → Nat)
    (next : ∀ s, subtotal wt u e.lane [16,8,4,2,1] s →
      Walk e n 293 (m+5) ((286,s)::(270,wt)::(264,live)::(247,top)::
        logs_loaded c t sh r h (log e.lane)) tail) :
    Walk e (n+10) 283 m ((271,start)::(270,wt)::(264,live)::(247,top)::
      logs_loaded c t sh r h (log e.lane)) (sumRounds e log v u ++ tail) := by
  let j := e.lane.val
  have ok (ks : List Nat) (z : Nat) (h : subtotal wt u j ks z) : total log v u j ks z :=
    ⟨top,wt,peak',scaled,h⟩
  refine vary (pc:=283) (k:=16) (val:=start) code (u 16) (by decide) rfl rfl rfl
    (ok [] start init) (AluOp.gives_f32_lt init) ?_
  refine Go.any (ns:=[u 16 (other 16 j),start]) code rfl rfl rfl rfl (AluOp.exists_gives_f32 ..) ?_
  intro z16 g16
  have h16 : subtotal wt u j [16] z16 := ⟨start,init,g16⟩
  refine vary (pc:=285) (k:=8) (val:=z16) code (u 8) (by decide) rfl rfl rfl
    (ok _ _ h16) (AluOp.gives_f32_lt g16) ?_
  refine Go.any (ns:=[u 8 (other 8 j),z16]) code rfl rfl rfl rfl (AluOp.exists_gives_f32 ..) ?_
  intro z8 g8
  have h8 : subtotal wt u j [16,8] z8 := ⟨z16,h16,g8⟩
  refine vary (pc:=287) (k:=4) (val:=z8) code (u 4) (by decide) rfl rfl rfl
    (ok _ _ h8) (AluOp.gives_f32_lt g8) ?_
  refine Go.any (ns:=[u 4 (other 4 j),z8]) code rfl rfl rfl rfl (AluOp.exists_gives_f32 ..) ?_
  intro z4 g4
  have h4 : subtotal wt u j [16,8,4] z4 := ⟨z8,h8,g4⟩
  refine vary (pc:=289) (k:=2) (val:=z4) code (u 2) (by decide) rfl rfl rfl
    (ok _ _ h4) (AluOp.gives_f32_lt g4) ?_
  refine Go.any (ns:=[u 2 (other 2 j),z4]) code rfl rfl rfl rfl (AluOp.exists_gives_f32 ..) ?_
  intro z2 g2
  have h2 : subtotal wt u j [16,8,4,2] z2 := ⟨z4,h4,g2⟩
  refine vary (pc:=291) (k:=1) (val:=z2) code (u 1) (by decide) rfl rfl rfl
    (ok _ _ h2) (AluOp.gives_f32_lt g2) ?_
  refine Go.any (ns:=[u 1 (other 1 j),z2]) code rfl rfl rfl rfl (AluOp.exists_gives_f32 ..) ?_
  intro s g1
  refine Go.sel ?_ (next s ⟨z2,h2,g1⟩)
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end Lachesis.FA4SplitContext.Combine
