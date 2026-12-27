import Kernels.SparseAttention.SharedOBar

/-! # No counted turn or data access in initialization -/

namespace Lachesis.SparseAttention.Memory.Panel.Checks
open Front

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {x y z j i w a r m p I pc : Nat} {q : Tree} {s : Frame} {b : Bool}
    {next : Told → Pick → Tree} {f : Nat → Nat}

theorem reserve (more : Checks H t (rowEnd 0 0) q) :
    Checks H t (rowEnd 0 0) (Tree.reserve t q) := by
  refine .ask ?_ (fun _ _ => meeting (by simp) fun _ _ => read ?_ (fun _ _ =>
    meeting ?_ (fun _ _ => more)))
  · rintro _ _ _ _ ⟨rfl,_⟩
    refine ⟨meetSite ?_,fun good => ?_⟩
    · unfold Tree.meetRecord Tree.allocTail
      split_ifs <;> simp [Bell,Tree.met,Named.arrival,StepOut.fail]
    · rw [(Tree.meetRecord_ok good).2.2.2]
      refine idle (s := rowEnd 0 0) ?_ (by simp [Chunk,Tree.met]) (by simp [Bulk,Tree.met]) trivial
      unfold Tree.allocTail
      split <;> simp [Quiet,Named.Mark,Named.arrival,Tree.met]
  · intro l h c z peer hit
    obtain rfl := List.mem_singleton.mp h
    obtain ⟨u,hu,eq⟩ := List.mem_map.mp hit
    have := List.mem_range.mp hu
    have := (Loc.byte.inj eq).2.2
    unfold Soft.PeerByte at peer
    omega
  · intro u v b st
    split <;> simp <;> rintro rfl <;> simp [Named.arrival]

private theorem publish {ws : List (Nat × MbCount)} (more : Checks H t (rowEnd 0 0) q) :
    Checks H t (rowEnd 0 0) (Tree.publish t pc ws q) := by
  refine meeting (by simp) (fun _ _ => ?_)
  split
  · induction ws with
    | nil => exact fence more
    | cons w ws ih =>
      exact record (by simp) (by intro; constructor <;> simp [Chunk,Bulk,Quiet,Named.Mark,Bell])
        (by simp [Accesses,Spot,Weak]) (fun _ => trivial) ih
  · exact more

theorem prologue (more : Checks H t (rowEnd 0 0) q) :
    Checks H t (rowEnd 0 0) (Tree.prologue t q) := by
  refine meeting (by simp) fun _ _ => meeting (by simp) fun _ _ => ?_
  have sync : Checks H t (rowEnd 0 0) (Tree.bar t 125 .start q) :=
    bar (z := rowEnd 0 0) (by unfold Soft.sync; split <;> rfl) rfl rfl rfl rfl nofun more
  unfold Tree.prepare
  split
  · exact reserve sync
  split
  · exact publish sync
  split
  · exact publish sync
  · exact sync

end Lachesis.SparseAttention.Memory.Panel.Checks
#print axioms Lachesis.SparseAttention.Memory.Panel.Checks.prologue
