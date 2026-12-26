import Kernels.TopkMask.LaneOffered
import Kernels.TopkMask.Publication
import Kernels.TopkMask.RadixTeamBound

/-! # The three blocks needed to bound an unfinished election

The zeroth bin load alone witnesses an acquire. Its counter threshold
requires all three release fences. Each release is after publication
of the issuing block's histogram, even on a partial execution. -/

namespace Lachesis.TopkMask.History.Tickets
open Front Exec Radix
set_option Elab.async false
variable {S : Launches} {H : History S} {T : ∀ t, H.Trace t} {F : ∀ t, (T t).Finish}
    {κ : Fin S.launches.length} {g c i d state : Nat} {C : Tickets T F κ g}

theorem others
    (P : H.Group κ (rawCounter κ.val g) (counter g) C.marks C.phase C.cta (C.last+1))
    (clean : ¬H.X.Failed) (_hc : Call state κ.val S.launches[κ])
    (A : Crew T κ c i) (gc : c/3 = g) (ready : A.Ready d 22)
    (plan : Timeline T F κ g 0 ((4*i+d)%3) C.rows
      (P.schedule (Sites.ordinary S.launches[κ].ℓ g) (some state))) :
    ∀ b < 3, ∃ B : Crew T κ (3*(c/3)+b%3) i, B.Ready d 3 := by
  have hz : 0 < 1024 := by decide
  have lane : BinLane κ g 0 (A.thread 0) :=
    ⟨A.launch _ hz,(congrArg (·/3) (A.cta _ hz)).trans gc,A.lane _ hz⟩
  obtain ⟨e,x,⟨step⟩⟩ := (ready.mono (by decide : 6 ≤ 22)).read_bin (by decide : 0 < 256)
  have got := (plan.load lane rfl step).1.reached le_rfl
  rw [Schedule.prior_digit step.hd,Nat.add_assoc] at got
  have line := (A.body 0).live
  have ord := (A.body 0).ordinary
  rw [((T (A.thread 0)).value line step.time.1).2] at ord
  have valid := (T (A.thread 0)).seq.valid_at line
  unfold assigned at valid
  have eq := congrArg (fun q : Fin S.launches.length => S.launches[q].ℓ) lane.launch
  rw [lane.group,eq] at ord valid
  have hu : d+1 < Sites.signals S.launches[κ].ℓ g i := by
    rw [Sites.signals,ite_eq_left ord]
    exact Nat.succ_lt_succ step.hd
  rw [C.count _ lane.launch lane.group] at line
  intro b hb
  obtain ⟨v,_,_,hv,hb',he,_,time⟩ := released (C := C) P clean hb hu got
  have vg : v.2.1.val/3 = g := by omega
  have live : i < (T v).seq.count := by rw [C.count _ hv vg]; exact line
  rw [Sites.beat,Sites.delay,ite_eq_left valid,ite_eq_left ord,ite_eq_right (by omega),
    Nat.add_sub_cancel] at time
  rw [gc,Nat.mod_eq_of_lt hb]
  refine Crew.offered (T := T) clean ?_ step.hd hv hb' live he ?_
  · rwa [show (3*g+b)/3 = g by omega]
  · rw [show (3*g+b)/3 = g by omega,time]

end Lachesis.TopkMask.History.Tickets
#print axioms Lachesis.TopkMask.History.Tickets.others
