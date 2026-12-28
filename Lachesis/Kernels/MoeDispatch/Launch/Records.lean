import Kernels.MoeDispatch.Prepare.Plan
import Kernels.MoeDispatch.Sanitize.Plan
import Kernels.MoeDispatch.Expert.Plan
import Kernels.MoeDispatch.Stage.Plan
import Kernels.MoeDispatch.Launch.Grid

/-! # Looking up a record on each local path

These equalities also apply to the path past the issued prefix. To obtain
an event in the graph, use a later observed event or a finished thread.
-/

namespace Lachesis.Dispatch
open Front Exec
variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {P : H.Prefix t (fun _ => True)} {r x u m v a : Nat} {d : Bool}

private theorem recd {n i : Nat} {z : Record} {rs : Actions}
    (path : P.toTrack.Path 0 n rs) (mem : (i,z) ∈ rs) : P.recd i = z :=
  (path.record mem).2.2

namespace Prepare.Plan
variable (p : Plan P r u)
include p

theorem grid : P.recd (entry t.1.val + Site.prepareGrid) = ⟨[[.asyncWait .grid]],[]⟩ :=
  recd p.walk.path (by simp [actions,beginGrid])

theorem done (zero : u = 0) :
    P.recd (entry t.1.val+19) =
      writeVec (heapVec t.1.val r At.done 4 1) .weak 4 [0] :=
  recd p.walk.path (by simp [actions,update,zero])

theorem sent : P.recd (joinAt (entry t.1.val) u+7) =
    writeVec (heapVec t.1.val r (At.sent u) 4 1) .weak 4 [0] :=
  recd p.walk.path (by simp [actions,clear])

theorem phase_read : P.recd (joinAt (entry t.1.val) u+8) =
    readVec (heapVec t.1.val r 0 4 1) .weak p.phase.told :=
  recd p.walk.path (by simp [actions,clear])

theorem received : P.recd (joinAt (entry t.1.val) u+18) =
    writeVec (heapVec t.1.val r (At.received (1-bank (p.phase.get 0)) u) 4 1) .weak 4 [2^32-1] :=
  recd p.walk.path (by simp [actions,clear])

end Prepare.Plan

namespace Sanitize.Plan
variable (p : Plan P r m x)
include p

theorem grid (hx : x < 8*m) :
    P.recd (entry t.1.val + Site.sanitizeGrid) = ⟨[[.asyncWait .grid]],[]⟩ :=
  recd p.walk.path (by simp [actions,hx,test])

theorem phase_read (hx : x < 8*m) : P.recd (entry t.1.val+22) =
    readVec (heapVec t.1.val r 0 4 1) .weak p.phase.told :=
  recd p.walk.path (by simp [actions,hx,test])

theorem count_read (hx : x < 8*m) : P.recd (entry t.1.val+30) =
    readVec (heapVec t.1.val r (At.received (bank (p.phase.get 0)) (x/m)) 4 1) .weak p.count.told :=
  recd p.walk.path (by simp [actions,hx,test])

theorem padded (hx : x < 8*m) (padding : ¬used x m p.count) (ha : a < 2) :
    P.recd (entry t.1.val+57+a) =
      writeVec (heapVec t.1.val r (At.array C.capacity m 2 + 32*x + 16*a) 4 4)
        .weak 4 [2^32-1,2^32-1,2^32-1,2^32-1] := by
  interval_cases a <;> exact recd p.walk.path (by simp [actions,hx,padding,clear])

end Sanitize.Plan

namespace Expert.Plan
variable (p : Plan P r m v d)
include p

theorem input (hv : v < 8*m*widths.sum/16) : P.recd (entry t.1.val+10) =
    readVec (heapVec t.1.val r (At.payload C.capacity+16*v) 4 4) .weak p.received :=
  recd p.walk.path (by simp [actions,receive,hv])

theorem output_read : P.recd (after (entry t.1.val) m v+4) =
    readVec (heapVec t.1.val 8 (16*v) 4 4) .weak p.y.told :=
  recd p.walk.path (by simp [actions,send])

theorem output_write : P.recd (after (entry t.1.val) m v+5) =
    writeVec (heapVec t.1.val (if d then r else 9)
      (if d then At.contributions C.capacity+16*v else 16*v) 4 4) .weak 4
      [p.y.get 0,p.y.get 1,p.y.get 2,p.y.get 3] :=
  recd p.walk.path (by simp [actions,send])

end Expert.Plan

namespace Stage.Plan
variable (p : Plan P r m x u d)
include p

theorem grid : P.recd (entry t.1.val + Site.stageGrid) = ⟨[[.asyncWait .grid]],[]⟩ :=
  recd p.walk.path (by simp [actions,beginGrid])

theorem phase_read : P.recd (entry t.1.val+15) =
    readVec (heapVec t.1.val r 0 4 1) .weak p.phase.told :=
  recd p.walk.path (by simp [actions,beginGrid])

theorem count_read (staged : d = false) : P.recd (entry t.1.val+33) =
    readVec (heapVec t.1.val r (At.received (bank (p.phase.get 0)) (x/m)) 4 1) .weak p.count.told :=
  recd p.walk.path (by simp [actions,staged,test])

private theorem copy_record {j : Nat} {z : Record} (staged : d = false)
    (live : used x m p.count) (active : u < 224)
    (mem : (j,z) ∈ copies t.1.val r C.capacity (entry t.1.val) x u p.vs) :
    P.recd j = z :=
  recd p.walk.path (by simp [actions,staged,live,active,mem])

theorem staged_read (staged : d = false) (live : used x m p.count)
    (active : u < 224) (ha : a < 4) :
    P.recd (entry t.1.val+60+a) =
      readVec (heapVec t.1.val 8 (x*rowBytes+16*u+3584*a) 4 4) .weak (p.vs a).told :=
  p.copy_record staged live active (List.mem_append_left _
    (List.mem_map.mpr ⟨a,List.mem_range.mpr ha,rfl⟩))

theorem staged_write (staged : d = false) (live : used x m p.count)
    (active : u < 224) (ha : a < 4) :
    P.recd (entry t.1.val+65+a) =
      writeVec (heapVec t.1.val r (At.contributions C.capacity+(x*rowBytes+16*u+3584*a)) 4 4)
        .weak 4 [(p.vs a).get 0,(p.vs a).get 1,(p.vs a).get 2,(p.vs a).get 3] :=
  p.copy_record staged live active (List.mem_append_right _
    (List.mem_map.mpr ⟨a,List.mem_range.mpr ha,rfl⟩))

theorem join (staged : d = false) :
    P.recd (joinAt (entry t.1.val) x u m p.count) = barrier (S := S) t 0 Site.stageBarrier p.meeting :=
  recd p.walk.path (by simp [actions,staged])

end Stage.Plan

end Lachesis.Dispatch
