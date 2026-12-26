import Kernels.TopkMask.RadixIssued

/-! # A completed vote

Supply the actual winner-to-leader transfers after the arithmetic
invariant has proved who won. The candidate writes its own lane
number and the new residual rank in two separate events. -/

namespace Lachesis.TopkMask.Radix.Crew
open Front
set_option Elab.async false

variable {S : Launches} {H : History S} {T : ∀ t, H.Trace t}
  {κ : Fin S.launches.length} {c i d j l : Nat} {A : Crew T κ c i}

private def offered (A : Crew T κ c i) (d j l : Nat) :=
  if l = 0 then j else AluOp.apply (.sub 32) [(A.cells d j).rank,(A.cells d j).neighbor j]

private theorem offered_lt (A : Crew T κ c i) (d l : Nat) (hj : j < 256) :
    A.offered d j l < 2^32 := by
  unfold offered
  split
  · omega
  · rw [Flow.a_sub]
    unfold ofInt
    omega

private theorem voted (clean : ¬H.X.Failed) (between : A.Between)
    (ready : A.Ready d 25) (hj : j < 256) (hl : l < 2)
    (win : (572,(A.cells d j).offer (A.thread j)) ∈ (A.cells d j).segment (A.thread j) i 0 d 23)
    (only : ∀ v < 256, ∀ z, (572,z) ∈ (A.cells d v).segment (A.thread v) i 0 d 23 → v = j) :
    Transfer H.X (A.offered d j l) (loaded (A.cells d 0).election.pair l) := by
  have lane := A.lane j (by omega)
  have hu := A.active hj
  have h := (A.cells d j).vote_get i ((T (A.thread j)).seq.atRow i).phase d hu
    ((A.cells d j).vote_only win).2.1
  have own : (((A.cells d j).offer (A.thread j)).own[0]?).bind (·[l]?) =
      some (.acc ⟨Lane.sharedWord (A.thread j) (2056+4*l),.write .weak (A.offered d j l)⟩) := by
    rw [PassData.offer,lane]
    rw [← Nat.mod_eq_of_lt (A.offered_lt d l hj)]
    interval_cases l <;> rfl
  obtain ⟨E,⟨store⟩⟩ := ready j (by omega) 23 (by decide) h own
  have hit := ((A.cells d 0).leader_get i ((T (A.thread 0)).seq.atRow i).phase d
    (A.lane 0 (by decide))).1
  obtain ⟨R,⟨load⟩⟩ := ready 0 (by decide) 24 (by decide) hit (k := 0) (l := l)
    (x := .acc ⟨Lane.sharedWord (A.thread 0) (2056+4*l),
      .read .weak .ret ((A.cells d 0).election.pair.1.own l)⟩) (by interval_cases l <;> rfl)
  refine transfer (j := j) (u := 0) (b := 23) (b' := 24) (o := 2056+4*l) clean (between.writers d)
    (by omega) (by decide) (by omega) (by decide) store load (A.offered_lt d l hj) (Val.loads ..) ?_
  intro v hv a lo hi pc op write F other
  rcases other.access.pair_writer write (by omega) with h'|⟨rfl,rfl,_⟩|h'
  · omega
  · have member : (572,other.z) ∈ (A.cells d v).segment (A.thread v) i 0 d 23 :=
      List.mem_of_getElem? other.hit
    have small := ((A.cells d v).vote_only member).1
    rw [A.lane v hv] at small
    exact ⟨only v small _ member,rfl,rfl⟩
  · omega

theorem election (clean : ¬H.X.Failed) (between : A.Between) (ready : A.Ready d 25) :
    Election H.X (A.sums d) d (A.pair d 0) (A.pair d 1)
      (A.pair (d+1) 0) (A.pair (d+1) 1) := by
  refine Radix.election (i := i) (phase := 0) A.thread (A.cells d)
    (fun j hj => A.lane j (by omega)) ?_ ?_ ?_
  · intro j hj
    apply vote_reads clean between (ready.mono (by decide)) hj
    intro pc pos z x _ hit own
    exact ready j (by omega) 23 (by decide) hit own
  · exact opening clean between (ready.mono (by decide)) (j := 0) (l := 0)
      (by decide) (by decide)
  · intro j hj win only
    exact ⟨voted clean between ready hj (l := 0) (by decide) win only,
      voted clean between ready hj (l := 1) (by decide) win only⟩

end Lachesis.TopkMask.Radix.Crew
#print axioms Lachesis.TopkMask.Radix.Crew.election
