import Kernels.SpeculativeTree.FinePhaseEnd
import Kernels.SpeculativeTree.FinePhasePlan
import Kernels.SpeculativeTree.FinePhaseCoarse
import Kernels.SpeculativeTree.FineScanEvents

/-! # Where each phase starts, its exact action list and its preferred replies

All lists inside a phase use instruction numbers starting at zero.
Plan.add places them immediately after the preceding phase and changes
the reply test at that same instruction boundary. -/

namespace Lachesis.SpeculativeTree.Fine
open Front
open CoarseStage (crossing)
variable {S : Launches}

structure Detail where
  reduction : Reduction
  sum : Told
  lane : LaneScan
  warp : WarpScan
  flags : Told
  edges : Told
  proposals : Proposals
  candidate : Candidate
  max : Told

structure Trace where
  coarse : CoarseStage.Trace
  y : Nat
  detail : Detail
  last : Told

def coarsePlan (d : CoarseStage.Trace) (x : Batch) (t : S.Thread) : Plan :=
  ⟨d.second+1,fun _ => CoarseStage.allow (S:=S) x t,d.events x t⟩

def reduced (p : Plan) (x : Batch) (t : S.Thread) (c y : Nat) (d : Reduction) (u : Told) :=
  let p := p.add (frontSteps x t c) (frontAllow (S:=S) x t c y) (frontEvents x t c y 0 d)
  let p := p.add (totalSteps t) (totalAllow (S:=S) x t c) (totalEvents x t c 0 u)
  p.add 4 (sumAllow (S:=S) x t c) (totalRead x t c 0)

def scanned (p : Plan) (x : Batch) (t : S.Thread) (c : Nat) (l : LaneScan) (w : WarpScan) :=
  let p := p.add 57 (laneAllow x t c) (l.events x t c 0)
  let p := p.add (warpSteps t) (warpAllow (S:=S) x t c) (w.events x t c 0)
  p.add 2 (carryAllow (S:=S) x t c) (carryEvents x t c 0)

def compared (p : Plan) (x : Batch) (t : S.Thread) (c : Nat) (f e : Told) :=
  let p := p.add 21 (fun _ => True) (flagEvents x t c 0 f)
  p.add (edgeSteps t) (edgeAllow (S:=S) x t c) (edgeEvents x t c 0 e)

def proposed (p : Plan) (x : Batch) (t : S.Thread) (c : Nat) (d : Proposals) :=
  p.add (minSteps x t c) (fun _ => True) (d.events x t c 0)

def fallbackPlan (p : Plan) (x : Batch) (t : S.Thread) (c : Nat) (d : Candidate) (s : Told) :=
  if index x t.2.1.val = x.vocab then
    let p := p.add (candidateSteps t) (candidateAllow (S:=S) x t c) (d.events x t c 0)
    p.add (totalSteps t) (maximumAllow (S:=S) x t c) (maximumEvents x t c 0 s)
  else p.add 8 (candidateAllow (S:=S) x t c) (hitEvents x t 0 s)

def lastMeet (x : Batch) (t : S.Thread) :=
  if crossing x t.2.1.val = none then 2
  else if index x t.2.1.val = x.vocab then warpMeets t+6 else warpMeets t+4

def Detail.beforeMin (d : Detail) (p : Plan) (x : Batch) (t : S.Thread) (c y : Nat) :=
  let p := reduced p x t c y d.reduction d.sum
  let p := scanned p x t c d.lane d.warp
  compared p x t c d.flags d.edges

def Trace.beforeExit (d : Trace) (x : Batch) (t : S.Thread) :=
  let p := coarsePlan d.coarse x t
  match crossing x t.2.1.val with
  | none => p.add 7 (frontAllow (S:=S) x t 0 d.y) (opening x t 0)
  | some c =>
    let p := d.detail.beforeMin p x t c d.y
    let p := proposed p x t c d.detail.proposals
    fallbackPlan p x t c d.detail.candidate d.detail.max

def Trace.plan (d : Trace) (x : Batch) (t : S.Thread) :=
  (d.beforeExit x t).add (exitSteps x t) (exitAllow x t) (exitEvents x t 0 (lastMeet x t) d.last)

structure Trace.Fits (d : Trace) (x : Batch) (t : S.Thread) : Prop where
  coarse : d.coarse.Fits x t
  word : d.y < 2^32
  value : Float.f32.ex false d.y = Float.f32.ex false (CoarseStage.scaled x t.2.1.val)

def Trace.Ran {n : Nat} {calls : Nat → Batch} (d : Trace)
    (H : History S programs n calls) (t : S.Thread) :=
  let x := calls (t.1.val/3)
  d.Fits x t ∧ Reached H t (d.plan x t) (S.prog.env t).code.length (lastMeet x t+1) []

end Lachesis.SpeculativeTree.Fine
