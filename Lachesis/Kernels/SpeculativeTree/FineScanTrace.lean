import Kernels.SpeculativeTree.FineLocal
import Kernels.SpeculativeTree.FineTree
import Kernels.SpeculativeTree.FineMeet

/-! # The local scan between the reduction and the token tests

After its own 32-lane tree each warp publishes a total at its warp
number. Warp zero turns that array into an exclusive scan in place.
Two barriers separate the three successive uses of the array. -/

namespace Lachesis.SpeculativeTree.Fine
open Front Flow
open FinalShared (read write dynName)
variable {S : Launches}

def warpSteps (t : S.Thread) := if t.2.2.val < 32 then 54 else 4
def warpMeets (t : S.Thread) := if t.2.2.val < 32 then 32 else 22

def parts (x : Batch) (t : S.Thread) (c y : Nat) : Regs :=
  let p := part x t.2.1.val c t.2.2.val
  [(376,p 3),(377,p 4)] ++ at439 x t c y

def at552 (x : Batch) (t : S.Thread) (c y : Nat) : Regs :=
  let u := t.2.2.val
  let p := part x t.2.1.val c u
  [(504,carry x t.2.1.val c u),(376,p 3),(377,p 4),(502,ind (u ≠ 0))] ++ at439 x t c y

def laneInput (x : Batch) (t : S.Thread) (c : Nat) :=
  lanes x t.2.1.val c (t.2.2.val/32)

def at496 (x : Batch) (t : S.Thread) (c y : Nat) : Regs :=
  let l := t.2.2.val%32
  [(441,down (laneInput x t c) 5 l),(381,l%2),(387,(l+1)%4),
   (393,(l+1)%8),(399,(l+1)%16),(405,(l+1)%32),(411,l)] ++ parts x t c y

def at550 (x : Batch) (t : S.Thread) (c y : Nat) : Regs :=
  let u := t.2.2.val
  [(502,ind (u ≠ 0)),(441,down (laneInput x t c) 5 (u%32))] ++ parts x t c y

structure LaneReads (x : Batch) (t : S.Thread) (c : Nat) (allow : Record → Prop) : Prop where
  rise : ∀ k < 5, OffersAt (S:=S) t (9+k) (442+5*k) (up (laneInput x t c) k) allow
  idx : OffersAt (S:=S) t 14 467 (up (laneInput x t c) 5) allow
  fall : ∀ k < 5, OffersAt (S:=S) t (15+k) (471+5*k) (down (laneInput x t c) k) allow
  sync : BarAt (S:=S) t 20 495 allow

structure WarpReads (x : Batch) (t : S.Thread) (c : Nat) (allow : Record → Prop) : Prop where
  load : t.2.2.val < 32 → ∀ v, allow (read (S:=S) t dynName (4*t.2.2.val) v) ↔
    v = .num (warps x t.2.1.val c t.2.2.val)
  rise : t.2.2.val < 32 → ∀ k < 5,
    OffersAt (S:=S) t (21+k) (512+3*k) (up (warps x t.2.1.val c) k) allow
  fall : t.2.2.val < 32 → ∀ k < 5,
    OffersAt (S:=S) t (26+k) (528+4*k) (down (warps x t.2.1.val c) k) allow
  sync : BarAt (S:=S) t (warpMeets t-1) 549 allow

def CarryReads (x : Batch) (t : S.Thread) (c : Nat) (allow : Record → Prop) :=
  ∀ v, allow (read (S:=S) t dynName (4*(t.2.2.val/32)) v) ↔
    v = .num (down (warps x t.2.1.val c) 5 (t.2.2.val/32))

structure LaneScan where
  rise : Nat → Told
  idx : Told
  fall : Nat → Told
  sync : Told

structure WarpScan where
  rise : Nat → Told
  fall : Nat → Told
  sync : Told

def series (t : S.Thread) (j m pc stride : Nat) (f : Nat → Nat → Nat) (d : Nat → Told) :=
  (List.range 5).map fun k =>
    (j+stride*k,Dispatch.ballot (S:=S) t (m+k) (pc+stride*k) (f k (t.2.2.val%32)) (d k))

def LaneScan.events (d : LaneScan) (x : Batch) (t : S.Thread) (c j : Nat) :=
  let f := laneInput x t c
  series t (j+3) 9 442 5 (up f) d.rise ++
  [(j+28,Dispatch.ballot (S:=S) t 14 467 (up f 5 (t.2.2.val%32)) d.idx)] ++
  series t (j+32) 15 471 5 (down f) d.fall ++
  [(j+55,write (S:=S) t dynName (4*(t.2.2.val/32)) (warps x t.2.1.val c (t.2.2.val/32))),
   (j+56,Dispatch.barrier (S:=S) t 20 495 d.sync)]

def WarpScan.events (d : WarpScan) (x : Batch) (t : S.Thread) (c j : Nat) :=
  let f := warps x t.2.1.val c
  let u := t.2.2.val
  (if u < 32 then
    [(j+15,read (S:=S) t dynName (4*u) (.num (f u)))] ++
    series t (j+16) 21 512 3 (up f) d.rise ++
    series t (j+32) 26 528 4 (down f) d.fall ++
    [(j+51,write (S:=S) t dynName (4*u) (down f 5 u))]
  else []) ++ [(j+(warpSteps t-1),Dispatch.barrier (S:=S) t (warpMeets t-1) 549 d.sync)]

def carryEvents (x : Batch) (t : S.Thread) (c j : Nat) :=
  let w := t.2.2.val/32
  [(j,read (S:=S) t dynName (4*w) (.num (down (warps x t.2.1.val c) 5 w)))]

end Lachesis.SpeculativeTree.Fine
