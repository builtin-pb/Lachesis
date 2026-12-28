import Kernels.FA4SplitContext.CombineChoice

/-! # The floating-point maximum C303–315

Keep the exact comparison/selection circuit in the first round. In the
four max.f32 rounds the possible NaN words come from AluOp.gives.
Index each proposed reply by shuffle stride and then sender lane.
-/

namespace Lachesis.FA4SplitContext.Combine
open Front Flow Prepare
open FA4Causal (G)
open Lachesis.Float (f32)

variable {L : Type} {e : Env Reg L} {n m W : Nat} {tail : List (Entry L)}
  {c : Call} {t sh r h : Nat} {log : Nat → Nat}

def pairPeak (x y : Nat) :=
  let p := (AluOp.fsetp ⟨true,true,false,false⟩ f32 false 1).apply [x,y]
  let q := (AluOp.fsetp ⟨false,false,false,true⟩ f32 false 1).apply [y,y]
  AluOp.selp.apply [y,AluOp.selp.apply [y,x,p],q]

def peak (log : Nat → Nat) (v : Nat → Nat → Nat) (j : Nat) (ks : List Nat) : Nat → Prop :=
  ks.foldl (fun P k y => ∃ x, P x ∧ G (.pick true false 2) [x,v k (other k j)] y)
    (fun x => x = pairPeak (log j) (log (other 16 j)))

def peakRounds (e : Env Reg L) (log : Nat → Nat) (v : Nat → Nat → Nat) :=
  let good := peak log v e.lane
  [exchange e 251 log,options e 256 (good []) (v 8),options e 258 (good [8]) (v 4),
   options e 260 (good [8,4]) (v 2),options e 262 (good [8,4,2]) (v 1)]

private theorem pair_lt {x y : Nat} (hx : x < 2^32) (hy : y < 2^32) : pairPeak x y < 2^32 := by
  unfold pairPeak
  simp only [a_sel]
  split <;> first | assumption | split <;> assumption

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8000 in
theorem find_peak (code : OfText e combine.line 567 W)
    (bounded : ∀ i < 32, log i < 2^32) (v : Nat → Nat → Nat)
    (next : ∀ top, peak log v e.lane [8,4,2,1] top →
      Walk e n 264 (m+5) ((247,top)::logs_loaded c t sh r h (log e.lane)) tail) :
    Walk e (n+13) 251 m (logs_loaded c t sh r h (log e.lane)) (peakRounds e log v ++ tail) := by
  let j := e.lane.val
  let x := log j
  let y := log (other 16 j)
  let p := (AluOp.fsetp ⟨true,true,false,false⟩ f32 false 1).apply [x,y]
  let q := (AluOp.fsetp ⟨false,false,false,true⟩ f32 false 1).apply [y,y]
  let a := AluOp.selp.apply [y,x,p]
  let u := pairPeak x y
  have hx := bounded j e.lane.isLt
  have hu : u < 2^32 := pair_lt hx (bounded _ (Nat.mod_lt _ (by decide)))
  refine cross (pc:=251) (k:=16) (val:=x) code log (by decide) rfl rfl rfl rfl hx ?_
  refine Go.alu (ns:=[x,y]) (w:=p) code rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (ns:=[y,y]) (w:=q) code rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (ns:=[y,x,p]) (w:=a) code rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (ns:=[y,a,q]) (w:=u) code rfl rfl rfl rfl rfl rfl ?_
  have good : peak log v j [] u := rfl
  refine vary (pc:=256) (k:=8) (val:=u) code (v 8) (by decide) rfl rfl rfl good hu ?_
  refine Go.any (ns:=[u,v 8 (other 8 j)]) code rfl rfl rfl rfl (AluOp.exists_gives_f32 ..) ?_
  intro u8 g8
  have h8 : peak log v j [8] u8 := ⟨u,good,g8⟩
  refine vary (pc:=258) (k:=4) (val:=u8) code (v 4) (by decide) rfl rfl rfl h8
    (AluOp.gives_f32_lt g8) ?_
  refine Go.any (ns:=[u8,v 4 (other 4 j)]) code rfl rfl rfl rfl (AluOp.exists_gives_f32 ..) ?_
  intro u4 g4
  have h4 : peak log v j [8,4] u4 := ⟨u8,h8,g4⟩
  refine vary (pc:=260) (k:=2) (val:=u4) code (v 2) (by decide) rfl rfl rfl h4
    (AluOp.gives_f32_lt g4) ?_
  refine Go.any (ns:=[u4,v 2 (other 2 j)]) code rfl rfl rfl rfl (AluOp.exists_gives_f32 ..) ?_
  intro u2 g2
  have h2 : peak log v j [8,4,2] u2 := ⟨u4,h4,g2⟩
  refine vary (pc:=262) (k:=1) (val:=u2) code (v 1) (by decide) rfl rfl rfl h2
    (AluOp.gives_f32_lt g2) ?_
  refine Go.any (ns:=[u2,v 1 (other 1 j)]) code rfl rfl rfl rfl (AluOp.exists_gives_f32 ..) ?_
  intro top g1
  refine Go.sel ?_ (next top ⟨u2,h2,g1⟩)
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end Lachesis.FA4SplitContext.Combine
