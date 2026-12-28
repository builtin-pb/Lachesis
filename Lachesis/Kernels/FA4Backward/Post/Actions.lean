import Kernels.FA4Backward.Post.Meetings
import Kernels.FA4Backward.Post.Loads
import Kernels.FA4Backward.Post.Shared

/-! # Converter actions

The first warp instruction broadcasts the base of the dynamic array.
Only Q fences the proxy and visits barrier eight. All warps then visit
barrier zero. Load zero belongs to the first output's branch. -/

namespace Lachesis.Backward.Post
open Front Setup Script
open AllReduce (readVec writeVec)

inductive Act where
  | start
  | sync
  | load (j : Nat)
  | spill (j : Nat)
  | fence
  | reload (j : Nat)
  | store (j : Nat)
  | exit

variable {S : Launches} (D : Setup S) (x : Grad) (t : S.Thread)

def announce (u : Told) := shuffleRecord t 0 (broadcastSite x) 1024 0 u

def quartet (w : Nat → Nat) (j : Nat) := [w (4*j),w (4*j+1),w (4*j+2),w (4*j+3)]

def spillRecord (j : Nat) (w : Nat → Nat) :=
  writeVec (sharedVec t (scatter x t j)) .weak 4 (quartet w j)

def fence : Record := ⟨[[.fence (.proxy (.sp .shared))]],[]⟩

def reload (j : Nat) (u : Told) := readVec (sharedVec t (gather t j)) .weak u

def stored (j : Nat) (vs : List Nat) :=
  writeVec (D.vector t (dest D x t j) 4 4) .weak 4 vs

def Shape : Act → Nat → Record → Prop
  | .start, _, r => r = Entry.start
  | .sync, m, r => meeting x t m r
  | .load j, _, r => j < 32 ∧ ∃ u, r = loadRecord D x t j u
  | .spill j, _, r => j < 16 ∧ ∃ w, r = spillRecord x t j w
  | .fence, _, r => r = fence
  | .reload j, _, r => j < 16 ∧ ∃ u, r = reload t j u
  | .store j, _, r => j < 16 ∧ row t j < left D x t ∧ ∃ vs, r = stored D x t j vs
  | .exit, _, r => r = exitRecord

def script (finish : List Record → Prop) : Script Act where
  shape := Shape D x t
  reply a m r := match a with
    | .sync => if m = 0 then Broadcast r else BarReply r
    | _ => True
  meetings a := match a with
    | .sync => 1
    | _ => 0
  finish := finish

def spillLog (r : Nat → Nat) (k : Nat) := ((List.range k).map fun j => spillRecord x t j r).reverse

def barriers : List Act := if x = .q then [.fence,.sync,.sync] else [.sync]

def crossed (u v : Told) : List Record :=
  if x = .q then [barRecord t 2 341 0 0 v,barRecord t 1 340 8 128 u,fence]
  else [barRecord t 1 300 0 0 v]

def reloads (u : Nat → Told) (k : Nat) :=
  ((List.range k).map fun j => reload t (j+1) (u (j+1))).reverse

def lastSlot := if x = .q then 3 else 2

def branch (j : Nat) : List Act :=
  if row t j < left D x t then (if j = 0 then [.reload j,.store j] else [.store j]) else []

def outputs := ((List.range 16).flatMap (branch D x t)) ++ [Act.exit]

def program :=
  Act.start :: .sync :: ((List.range 32).map Act.load ++ ((List.range 16).map Act.spill ++
    (barriers x ++ (((List.range 15).map fun j => Act.reload (j+1)) ++ outputs D x t))))

end Lachesis.Backward.Post
