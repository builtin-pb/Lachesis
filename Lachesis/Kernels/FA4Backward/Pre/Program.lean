import Kernels.FA4Backward.Pre.Butterfly
import Kernels.FA4Backward.Pre.Stores
import Kernels.FA4Backward.Positions

/-! # The preprocess as one script

Every complete path keeps the actual values chosen at the loads, shuffles
and arithmetic operations. No assumption about input values is needed
to follow the control flow. -/

namespace Lachesis.Backward.Pre
open Front Setup Lachesis.Flow
open Script (shuffleRecord partner ShflReply)
open AllReduce (readVec)

inductive Act where
  | start
  | saved
  | input (x : Buffer) (j : Nat)
  | signal
  | shuffle (i : Nat)
  | dot (j : Nat)
  | zero (j : Nat)
  | stat
  | exit

variable {S : Launches} (D : Setup S) (t : S.Thread)

def body :=
  actions Act.input ++ ((Act.signal) ::
  ((List.range 32).map Act.shuffle ++ (dotActions t Act.dot ++
  ((List.range 16).map Act.zero ++ (if tid t < 128 then [Act.stat,.exit] else [.exit])))))

def program : List Act :=
  .start :: (if tid t < left D t then .saved :: body t else body t)

def Shape : Act → Nat → Record → Prop
  | .start, _, r => r = grid
  | .saved, _, r => ∃ u, r = readVec (logs D t) .weak u
  | .input x j, _, r => j < 8 ∧ (x = .o ∨ x = .g) ∧ ∃ u, r = readVec (inputs D t x j) .weak u
  | .signal, _, r => ∃ b, r = signal b
  | .shuffle i, m, r => m = i ∧ ∃ x u, r = shuffleRecord t i (site i) x (partner t (distance i)) u
  | .dot j, _, r => ∃ w, r = dotRecord D t j w
  | .zero j, _, r => r = clearRecord D t j
  | .stat, _, r => ∃ w, r = logRecord D t w
  | .exit, _, r => r = Script.exitRecord

structure Calculation where
  x : Nat
  before : List Record
  input : Inputs
  dep : Bool
  lane : Nat → Nat → Nat
  steps : Nat → Round
  after : List Record

def Calculation.Good (c : Calculation) :=
  LogRead D t c.x c.before ∧ FmaTrace c.input c.lane ∧
  (∀ i < 32, Added t c.lane c.steps i) ∧ LogStore D t c.x c.after

def Calculation.records (c : Calculation) :=
  Script.exitRecord :: (c.after ++ (((List.range 16).map (clearRecord D t)).reverse ++
    (dotLog D t (sums c.steps) ++ (exchanges t c.lane c.steps 32 ++
      (signal c.dep :: (c.input.log D t ++ (c.before ++ [grid])))))))

def script : Script Act where
  shape := Shape D t
  reply a _ s := match a with
    | .shuffle _ => ShflReply s
    | _ => True
  meetings a := match a with
    | .shuffle _ => 1
    | _ => 0
  finish rs := ∃ c : Calculation, c.Good D t ∧ rs = c.records D t

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {D t}

theorem simulate (h : Active D t) :
    Sim (S.prog.env t) (fun _ _ => True) ((script D t).plan t)
      573 (S.prog.env t).start (program D t,[]) := by
  have rd : Reads D t (script D t) Act.input :=
    ⟨fun _ _ => rfl,fun _ _ hx hj w => ⟨hj,hx,w,rfl⟩⟩
  have sh : Butterflies t (script D t) Act.shuffle :=
    ⟨fun _ _ => rfl,fun _ _ x u => ⟨rfl,x,u,rfl⟩,fun _ _ _ ok => ok⟩
  have dot : Dots D t (script D t) 32 Act.dot :=
    ⟨fun _ _ => rfl,fun _ _ w => ⟨w,rfl⟩⟩
  refine enter (p:=script D t) (n:=524) (K:=fun _ => True) (f:=body t)
    (g:=.start) (a:=.saved) h rfl rfl rfl (fun u => ⟨u,rfl⟩) trivial ?_
  intro u x before first
  refine setup_slices (n:=507) h ?_
  unfold body
  refine read_inputs (n:=420) h rd ?_
  intro input
  refine dependents (n:=415) h input rfl (fun b => ⟨b,rfl⟩) ?_
  intro dep
  refine fma (n:=158) h input (saved_range D t u x) ?_
  intro lane products
  refine Butterfly.walk (n:=94) h sh lane ?_
  intro steps added
  refine write_dots (n:=49) h dot (sums steps) ?_
  refine stores (z:=Act.zero) (a:=Act.stat) (e:=Act.exit) h
    (fun _ _ => rfl) (fun _ _ => rfl) rfl (fun w => ⟨w,rfl⟩) rfl rfl trivial ?_
  intro after last
  exact ⟨⟨x,before,input,dep,lane,steps,after⟩,⟨first,products,added,last⟩,rfl⟩

end Lachesis.Backward.Pre
#print axioms Lachesis.Backward.Pre.simulate
