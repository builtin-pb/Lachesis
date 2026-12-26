import Kernels.TopkMask.RadixPeriods
import Kernels.TopkMask.DigitClock

/-! # Positions of actual accesses to a bin -/

namespace Lachesis.TopkMask.Radix
open Front Schedule
set_option Elab.async false

variable {S : Launches} {H : History S} {T : ∀ t, H.Trace t}
  {F : ∀ t, (T t).Finish} {κ : Fin S.launches.length} {g u s N i d n b pc : Nat}
  {D : Schedule H.X} {e : H.E} {x : Ev (Option Nat × Loc)} {t : S.Thread}
  {r : Row (T t) i}

theorem BinLane.active (ht : BinLane κ g u t) (h : r.At d b pc e x) :
    Sites.ordinary S.launches[κ].ℓ g i := by
  have sel := r.ordinary
  rw [((T t).value r.live h.time.1).2,ht.group] at sel
  exact (congrArg (fun k : Fin S.launches.length =>
    Sites.ordinary S.launches[k].ℓ g i) ht.launch) ▸ sel

namespace Timeline
variable (P : Timeline T F κ g u s N D)
include P

theorem lane_limit (ht : BinLane κ g u t) (live : i < (T t).seq.count) : i < N := by
  rwa [P.total t ht.launch ht.group] at live

theorem add_rank (ht : BinLane κ g u t) (slot : s = (4*i+d)%3) (h : r.At d 2 442 e x) :
    Ranked D (Sites.ordinary S.launches[κ].ℓ g) s N e (3*(4*i+d)+1) := by
  have hd := h.hd
  have hi := P.lane_limit ht r.live
  have act := ht.active h
  obtain ⟨acq,pub⟩ := P.add ht slot h
  exact ⟨_,_,.digit (j := 0) (k := 4*i+d) (by rwa [show (4*i+d)/4 = i by omega])
    (by omega) slot (by decide),acq,fun _ => pub⟩

theorem load_rank (ht : BinLane κ g u t) (slot : s = (4*i+d)%3) (h : r.At d 5 466 e x) :
    Ranked D (Sites.ordinary S.launches[κ].ℓ g) s N e (3*(4*i+d)+2) := by
  have hd := h.hd
  have hi := P.lane_limit ht r.live
  have act := ht.active h
  obtain ⟨acq,pub⟩ := P.load ht slot h
  exact ⟨_,_,.digit (j := 1) (k := 4*i+d) (by rwa [show (4*i+d)/4 = i by omega])
    (by omega) slot (by decide),acq,fun _ => pub⟩

theorem clear_rank (h : Clear T κ g u s n e) :
    Ranked D (Sites.ordinary S.launches[κ].ℓ g) s N e (3*n) := by
  obtain ⟨acq,pub⟩ := P.clear h
  refine ⟨_,_,?_,acq,fun _ => pub⟩
  cases h with
  | @digit t i d _ r ht _ slot step =>
    have hd := step.hd
    have hi := P.lane_limit ht r.live
    exact .clear (by omega) (by omega) slot (.inl (by
      rw [show (4*i+d+1-1)/4 = i by omega]
      exact ht.active step))
  | @copy t i _ r ht _ slot step =>
    have hi := P.lane_limit ht r.live
    exact .clear (by omega) (by omega) slot (.inr (by omega))

theorem reset_rank (h : H.Cleared κ g T F s u t e) :
    Ranked D (Sites.ordinary S.launches[κ].ℓ g) s N e (12*N+1) :=
  ⟨_,_,.reset,P.reset h,fun bad => (lt_irrefl _ bad).elim⟩

end Timeline
end Lachesis.TopkMask.Radix
#print axioms Lachesis.TopkMask.Radix.Timeline.clear_rank
