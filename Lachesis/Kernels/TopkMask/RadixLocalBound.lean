import Kernels.TopkMask.RadixLocalPhase
import Kernels.TopkMask.RadixBound

/-! # At most one contribution per staged word

The event name identifies the lane and its action position. The
position of a read strictly increases with the visit number, including
where the previous visit did not contribute. -/

namespace Lachesis.TopkMask.Radix.Crew
open Front
set_option Elab.async false

variable {S : Launches} {H : History S} {T : ∀ t, H.Trace t}
  {κ : Fin S.launches.length} {c i d j u k j' k' : Nat} {A : Crew T κ c i} {E : H.E}

theorem Visit.indices (h : A.Visit d u E j k) (g : A.Visit d u E j' k') : j = j' ∧ k = k' := by
  obtain ⟨_,_,a,pa⟩ := h.step
  obtain ⟨_,_,b,pb⟩ := g.step
  have eq := (Event.own.inj (a.event.symm.trans b.event)).1
  have ej := congrArg (fun t : S.Thread => t.2.2.val) eq
  change (A.thread j).2.2.val = (A.thread j').2.2.val at ej
  rw [A.lane j h.lane,A.lane j' g.lane] at ej
  subst j'
  refine ⟨rfl,?_⟩
  have pos := congrArg Prod.snd (Event.own.inj (a.event.symm.trans b.event)).2.1
  have idx := (T (A.thread j)).path.inc.injective pos
  have atEq : a.j = b.j := Nat.add_left_cancel (Nat.add_left_cancel idx)
  let x := A.cells d j
  have inc : StrictMono (Local.readAt (A.thread j) d x.pivot x.keys) := by
    intro l m hm
    exact block_lt (fun q => Local.entry (A.thread j) d x.pivot q (x.keys q)) (j := 0)
      hm (by simp [Local.entry])
  exact inc.injective (Nat.add_right_cancel (pa.symm.trans (atEq.trans pb)))

theorem occurrences (A : Crew T κ c i) (d u : Nat) :
    ∃ lane visit : H.E → Nat, ∀ E ∈ A.adds d u, A.Visit d u E (lane E) (visit E) := by
  classical
  have origin (E : H.E) : ∃ j k, E ∈ A.adds d u → A.Visit d u E j k := by
    by_cases he : E ∈ A.adds d u
    · obtain ⟨j,k,h⟩ := visit he
      exact ⟨j,k,fun _ => h⟩
    · exact ⟨0,0,fun h => (he h).elim⟩
  choose lane visit hv using origin
  exact ⟨lane,visit,hv⟩

theorem local_le (clean : ¬H.X.Failed) (between : A.Between) (ready : A.Ready d 3)
    (hu : u < 256) : loaded (A.cells d u).exchange.bin 0 ≤ maxLocal := by
  obtain ⟨R,phase,read⟩ := local_phase clean between ready hu
  obtain ⟨lane,k,v⟩ := A.occurrences d u
  refine phase.local_le H.ok (by rw [read]; exact Val.loads ..) lane k ?_ ?_
  · intro e he
    exact ⟨(v e he).lane,(v e he).index.trans_le (Lane.Count.visits H _).2⟩
  · intro e he f hf eq le
    exact (v e he).unique (by rw [eq,le]; exact v f hf)

end Lachesis.TopkMask.Radix.Crew
#print axioms Lachesis.TopkMask.Radix.Crew.local_le
