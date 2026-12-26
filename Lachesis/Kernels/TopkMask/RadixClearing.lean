import Kernels.TopkMask.Acquisition
import Kernels.TopkMask.Publication
import Kernels.TopkMask.RangeCopyClock
import Kernels.TopkMask.RadixRanking

/-! # Which release publishes a bin clear

A digit clears before its own signal. A copy clears after both
of its barriers. The next signal can therefore publish the clear
only if some barrier separates the two. A second copy supplies
that barrier after its own signal, delaying publication one row. -/

namespace Lachesis.TopkMask.History.Tickets
open Front Exec Radix Radix.Schedule
set_option Elab.async false

variable {S : Launches} {H : History S} {T : ∀ t, H.Trace t} {F : ∀ t, (T t).Finish}
    {κ : Fin S.launches.length} {g u s state : Nat}
    {C : Tickets T F κ g}
    (P : H.Group κ (rawCounter κ.val g) (counter g) C.marks C.phase C.cta (C.last+1))
    (clean : ¬H.X.Failed)

private theorem postpone {a b : Nat} {D : Schedule H.X} {e : H.E} (le : a ≤ b)
    (published : D.Reached a → D.Published a e) (reached : D.Reached b) :
    D.Published b e := by
  obtain ⟨k,hk,y,hy⟩ := reached
  obtain ⟨proxy,addr,q,hq,f,hf,edge⟩ := published ⟨k,le.trans hk,y,hy⟩
  exact ⟨proxy,addr,q,hq.trans le,f,hf,edge⟩

include clean in
theorem clearing (hc : Call state κ.val S.launches[κ]) {n e} (z : Clear T κ g u s n e) :
    let ord := Sites.ordinary S.launches[κ].ℓ g
    let D := P.schedule ord (some state)
    D.Acquired (priorClear ord n) e ∧
      (D.Reached (clearBy ord C.rows n) → D.Published (clearBy ord C.rows n) e) := by
  dsimp only
  have valid {t} (ht : BinLane κ g u t) (j : Nat) :
      row S.launches[κ].ℓ g j < TopkMask.rows S.launches[κ].ℓ ↔ j < C.rows := by
    rw [←C.count t ht.launch ht.group,(T t).seq.valid_iff,assigned,ht.group]
    rw [congrArg (fun k : Fin S.launches.length => S.launches[k].ℓ) ht.launch]
  cases z with
  | @digit t i d _ r ht _ _ a =>
    have hd := a.hd
    have live : i < C.rows := by rw [←C.count t ht.launch ht.group]; exact r.live
    have act := ht.active a
    have sig : Sites.signals S.launches[κ].ℓ g i = 5 := by rw [Sites.signals,ite_eq_left act]
    have time := a.clock clean
    rw [ht.group,congrArg (fun k : Fin S.launches.length => S.launches[k].ℓ) ht.launch] at time
    constructor
    · rw [priorClear,Nat.add_sub_cancel,show (4*i+d)/4 = i by omega,
        ite_eq_left act,prior_digit hd]
      refine acquire P clean hc ht.launch ht.group a.event live (by omega) ?_
      rw [time,Sites.beat,Sites.delay,ite_eq_left ((valid ht i).mpr live),ite_eq_left act]
      split <;> omega
    · refine postpone (a := 5*i+(d+1)) ?_ ?_
      · unfold clearBy prior; split <;> omega
      refine publish P clean hc ht.launch ht.group a.event a.nonbar (by omega) ?_
      rw [time,Sites.beat,Sites.delay,ite_eq_left ((valid ht i).mpr live),ite_eq_left act,
        ite_eq_right (Nat.succ_ne_zero _)]
      omega
  | @copy t i _ r ht _ _ a =>
    have live : i < C.rows := by rw [←C.count t ht.launch ht.group]; exact r.live
    have time := a.clock clean
    have copy := a.copied
    rw [ht.group,congrArg (fun k : Fin S.launches.length => S.launches[k].ℓ) ht.launch] at time copy
    have first (j : Nat) : 0 < Sites.signals S.launches[κ].ℓ g j := by unfold Sites.signals; split <;> decide
    constructor
    · rw [priorClear,show (4*i+4-1)/4 = i by omega,ite_eq_right copy]
      refine acquire P clean hc ht.launch ht.group a.event live (first i) ?_
      rw [time,Sites.beat,Sites.delay,ite_eq_left ((valid ht i).mpr live),ite_eq_right copy,Nat.add_zero]
      exact Sites.start_strict _ _ (Nat.lt_succ_self i)
    · rw [clearBy,show (4*i+4)/4 = i+1 by omega]
      split
      · rw [show prior (4*i+4)+5 = 5*(i+2)+0 by unfold prior; omega]
        refine publish P clean hc ht.launch ht.group a.event a.nonbar (first (i+2)) ?_
        rw [time,Sites.beat]
        exact (Sites.start_strict _ _ (Nat.lt_succ_self (i+1))).trans_le (Nat.le_add_right _ _)
      · rename_i immediate
        rw [show prior (4*i+4) = 5*(i+1)+0 by unfold prior; omega]
        refine publish P clean hc ht.launch ht.group a.event a.nonbar (first (i+1)) ?_
        rw [time,Sites.beat,Sites.delay]
        split
        · rename_i next
          rw [ite_eq_left (show Sites.ordinary S.launches[κ].ℓ g (i+1) from by
            by_contra h; exact immediate ⟨by omega,(valid ht _).mp next,h⟩)]
          simp
        · omega

end Lachesis.TopkMask.History.Tickets
#print axioms Lachesis.TopkMask.History.Tickets.clearing
