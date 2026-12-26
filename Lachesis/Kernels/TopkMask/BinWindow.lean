import Kernels.TopkMask.Acquisition
import Kernels.TopkMask.Publication
import Kernels.TopkMask.RadixRanking

/-! # The two global accesses in a digit

The signal between addition and load passes the histogram to the
scanning threads. The release after the fourth load is the opening
of the next row, or the final mark if this is the last row. -/

namespace Lachesis.TopkMask.History.Tickets
open Front Exec Radix Radix.Schedule
set_option Elab.async false
variable {S : Launches} {H : History S} {T : ∀ t, H.Trace t} {F : ∀ t, (T t).Finish}
    {κ : Fin S.launches.length} {g i u b state d v pc o : Nat} {t : S.Thread} {e : H.E}
    {op : Op Empty .thread} {C : Tickets T F κ g} {r : Radix.Row (T t) i}
    (P : H.Group κ (rawCounter κ.val g) (counter g) C.marks C.phase C.cta (C.last+1))
    (clean : ¬H.X.Failed)

theorem valid_row (C : Tickets T F κ g) (hi : i < C.rows) :
    row S.launches[κ].ℓ g i < TopkMask.rows S.launches[κ].ℓ := by
  obtain ⟨t,ht,hg,_,_⟩ := H.group_thread κ C.valid (c := 0) (u := 0) (by decide) (by decide)
  rw [←C.count t ht hg] at hi
  have h := (T t).seq.valid_at hi
  unfold assigned at h
  rwa [hg,congrArg (fun k : Fin S.launches.length => S.launches[k].ℓ) ht] at h

include clean in
theorem window (hc : Call state κ.val S.launches[κ]) (ht : BinLane κ g u t)
    (a : r.At d b pc e (.acc ⟨stateWord t o,op⟩)) (pos : b = 2 ∧ v = d ∨ b = 5 ∧ v = d+1) :
    let D := P.schedule (Sites.ordinary S.launches[κ].ℓ g) (some state)
    D.Acquired (5*i+v) e ∧ (D.Reached (5*i+v+1) → D.Published (5*i+v+1) e) := by
  have hd := a.hd
  have hi : i < C.rows := by rw [←C.count t ht.launch ht.group]; exact r.live
  have live := C.valid_row hi
  have act := ht.active a
  have sig : Sites.signals S.launches[κ].ℓ g i = 5 := by rw [Sites.signals,ite_eq_left act]
  have time := (a.clock clean).trans (congrArg₂
    (fun l g => Sites.start l g i + (4+25*d+b))
    (congrArg (fun k : Fin S.launches.length => S.launches[k].ℓ) ht.launch) ht.group)
  constructor
  · refine acquire P clean hc ht.launch ht.group a.event hi (by omega) ?_
    rw [time,Sites.beat,Sites.delay,ite_eq_left live,ite_eq_left act]
    split <;> omega
  · by_cases endRow : v = 4
    · rw [show 5*i+v+1 = 5*(i+1)+0 by omega]
      refine publish P clean hc ht.launch ht.group a.event a.nonbar
        (by unfold Sites.signals; split <;> decide) ?_
      rw [time,Sites.beat,Sites.start_next,Sites.width,ite_eq_left live,ite_eq_left act]
      unfold Sites.elapsed
      omega
    rw [Nat.add_assoc]
    refine publish P clean hc ht.launch ht.group a.event a.nonbar (by omega) ?_
    rw [time,Sites.beat,Sites.delay,ite_eq_left live,ite_eq_left act,ite_eq_right (Nat.succ_ne_zero _)]
    omega

end Lachesis.TopkMask.History.Tickets
#print axioms Lachesis.TopkMask.History.Tickets.window
