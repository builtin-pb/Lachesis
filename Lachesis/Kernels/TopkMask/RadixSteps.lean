import Kernels.TopkMask.RadixWindow

/-! # The eight scan stages from actual events

Writing the seed is stage zero. Thereafter either one or two loads
feed each update. For the final vote there is an extra barrier between
the last write and the load, with only the default pair in between. -/

namespace Lachesis.TopkMask.Radix.Crew
open Front
set_option Elab.async false

variable {S : Launches} {H : History S} {T : ∀ t, H.Trace t}
  {κ : Fin S.launches.length} {c i d j u a b pc : Nat} {A : Crew T κ c i}

def cells (A : Crew T κ c i) (d j : Nat) := (A.body j).data d

def sums (A : Crew T κ c i) (d : Nat) := table A.thread (A.cells d)

theorem active (A : Crew T κ c i) (hj : j < 256) : (A.thread j).2.2.val < 256 := by
  rw [A.lane j (by omega)]
  exact hj

theorem Ready.scan_store (ready : A.Ready d 22) (ha : a ≤ 8) (hj : j < 256) :
    ∃ E pc, Nonempty ((A.body j).At d (5+2*a) pc E
      (.acc ⟨Scan.word (A.thread j) j,.write .weak (A.sums d a j)⟩)) := by
  have hit : ∃ p pc : Nat, ((A.body j).segment d (5+2*a))[p]? =
      some (pc,Action.writes .weak [Scan.word (A.thread j) j]
        [(A.cells d j).amount (A.thread j) a]) := by
    have lane := A.lane j (by omega)
    let phase := ((T (A.thread j)).seq.atRow i).phase
    cases a with
    | zero =>
      have h := ((A.cells d j).seed_get i phase d (A.active hj)).2
      rw [lane] at h
      exact ⟨1,467,h⟩
    | succ a =>
      have h := (A.cells d j).save_get i phase d (show a < 8 from ha) (A.active hj)
      rw [lane] at h
      rw [show 5+2*(a+1) = 7+2*a by omega]
      exact ⟨0,_,h⟩
  obtain ⟨p,pc,h⟩ := hit
  obtain ⟨E,e⟩ := ready j (by omega) _ (by omega) h (k := 0) (l := 0)
    (x := .acc ⟨Scan.word (A.thread j) j,.write .weak (A.sums d a j)⟩) rfl
  exact ⟨E,pc,e⟩

/-- A read after stage a must see that stage's store. Only its
matching lane could write the word, and the next write is too late. -/
theorem scan_read {R : H.E} {v : Told × Pick}
    (clean : ¬H.X.Failed) (writers : A.Writers d) (ready : A.Ready d 22)
    (hj : j < 256) (hu : u < 256) (ha : a ≤ 8)
    (endAt : b = 6+2*a ∨ (a = 8 ∧ b = 23))
    (read : (A.body u).At d b pc R
      (.acc ⟨Scan.word (A.thread u) j,.read .weak .ret (v.1.own 0)⟩)) :
    Transfer H.X (A.sums d a j) (loaded v 0) := by
  obtain ⟨E,q,⟨store⟩⟩ := ready.scan_store ha hj
  refine transfer (o := 1024+4*j) clean writers (j := j) (u := u)
    (by omega) (by omega) (by omega) (by omega) store read
    (Nat.mod_lt _ (by decide)) (Val.loads ..) ?_
  intro v hv w start stop p op write f other
  obtain ⟨lane,_,site⟩ := other.access.scan_writer write (by omega) (by omega)
  rw [A.lane v hv] at lane
  have storeAcc : Access (A.thread j) i ((T (A.thread j)).seq.atRow i).phase d (5+2*a) q
      (.acc ⟨Lane.sharedWord (A.thread j) (1024+4*j),.write .weak (A.sums d a j)⟩) := store.access
  have src := (storeAcc.scan_writer rfl (by omega) (by omega)).2.2
  refine ⟨by omega,?_⟩
  rcases src with ⟨_,rfl⟩|⟨r,hr,_,rfl⟩ <;>
    rcases site with ⟨_,rfl⟩|⟨s,hs,_,rfl⟩
  · exact ⟨by omega,rfl⟩
  · omega
  · omega
  · obtain rfl : s = r := by omega
    exact ⟨by omega,rfl⟩

theorem scanning (clean : ¬H.X.Failed) (writers : A.Writers d) (ready : A.Ready d 22) :
    Scanning H.X (A.sums d) := by
  refine Radix.scanning A.thread (A.cells d) (fun j hj => A.lane j (by omega)) ?_ ?_
  · intro a ha j hj
    have lane := A.lane j (by omega)
    have get := ((A.cells d j).read_get i ((T (A.thread j)).seq.atRow i).phase d ha (A.active hj)).1
    rw [lane] at get
    let v := ((A.cells d j).scan a).self
    obtain ⟨_,⟨e⟩⟩ := ready j (by omega) (6+2*a) (by omega) get (k := 0) (l := 0)
      (x := .acc ⟨Scan.word (A.thread j) j,.read .weak .ret (v.1.own 0)⟩) rfl
    exact scan_read (v := v) clean writers ready hj hj ha.le (.inl rfl) e
  · intro a ha j near
    have hj : j < 256 := (Nat.le_add_right j _).trans_lt near
    have lane := A.lane j (by omega)
    have get := ((A.cells d j).read_get i ((T (A.thread j)).seq.atRow i).phase d ha (A.active hj)).2
    rw [lane] at get
    let v := ((A.cells d j).scan a).other
    obtain ⟨_,⟨e⟩⟩ := ready j (by omega) (6+2*a) (by omega) (get near) (k := 0) (l := 0)
      (x := .acc ⟨Scan.word (A.thread j) (j+2^a),.read .weak .ret (v.1.own 0)⟩) rfl
    exact scan_read (v := v) clean writers ready near hj ha.le (.inl rfl) e

end Lachesis.TopkMask.Radix.Crew
#print axioms Lachesis.TopkMask.Radix.Crew.scanning
