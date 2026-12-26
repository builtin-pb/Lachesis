import Kernels.TopkMask.BinWindow
import Kernels.TopkMask.RadixClearing
import Kernels.TopkMask.RangeClearExists
import Kernels.TopkMask.LaneAcquire

/-! # A schedule for each bin of an actual execution

Coverage of the current digit proves that all lanes reached its
publication segment. In particular the lane clearing a recycled bin
has already done so, including the case of a preceding copy row. -/

namespace Lachesis.TopkMask.History.Tickets
open Front Exec Radix Radix.Schedule
set_option Elab.async false
variable {S : Launches} {H : History S} {T : ∀ t, H.Trace t} {F : ∀ t, (T t).Finish}
    {κ : Fin S.launches.length} {g u s state n : Nat} {C : Tickets T F κ g}
    (P : H.Group κ (rawCounter κ.val g) (counter g) C.marks C.phase C.cta (C.last+1))
    (clean : ¬H.X.Failed)

include clean in
theorem recycled (hu : u < 256) (pos : 0 < n) (lt : n/4 < C.rows)
    (ord : Sites.ordinary S.launches[κ].ℓ g (n/4)) (slot : s = n%3)
    (got : (P.schedule (Sites.ordinary S.launches[κ].ℓ g) (some state)).Reached (prior n+1)) :
    ∃ e, Clear T κ g u s n e := by
  apply Clear.exists_of clean C.valid C.count hu pos lt ord slot
  intro t ht hg
  rw [show prior n+1 = 5*(n/4)+(n%4+1) by unfold prior; omega] at got
  have ok : n%4+1 < Sites.signals S.launches[κ].ℓ g (n/4) := by
    rw [Sites.signals,ite_eq_left ord]; omega
  obtain ⟨v,f,j,hv,hb,hf,_,time⟩ :=
    released P clean (b := t.2.1.val%3) (by omega) ok got
  apply (T t).reached hf (ht.trans hv.symm) (by omega)
  rw [time,Sites.beat,Sites.delay,ite_eq_left (C.valid_row lt),ite_eq_left ord,
    ite_eq_right (Nat.succ_ne_zero _)]
  omega

private theorem data {t : S.Thread} {i m d b pc : Nat} {x}
    (h : Radix.Access t i m d b pc x) (whereAt : b = 2 ∧ pc = 442 ∨ b = 5 ∧ pc = 466) :
    ∃ o op, x = .acc ⟨stateWord t o,op⟩ := by
  cases h <;> first | exact ⟨_,_,rfl⟩ | omega

include clean in
theorem timeline (hc : Call state κ.val S.launches[κ]) (hu : u < 256) (hs : s < 3) :
    Timeline T F κ g u s C.rows (P.schedule (Sites.ordinary S.launches[κ].ℓ g) (some state)) where
  lane := hu
  slot := hs
  total := C.count
  add := by
    intro t i d e x r ht _ a
    rw [prior_digit a.hd]
    obtain ⟨_,_,rfl⟩ := data a.access (by decide)
    exact window P clean hc ht a (.inl ⟨rfl,rfl⟩)
  load := by
    intro t i d e x r ht _ a
    rw [prior_digit a.hd,show 5*i+d+2 = 5*i+(d+1)+1 by omega,Nat.add_assoc (5*i) d 1]
    obtain ⟨_,_,rfl⟩ := data a.access (by decide)
    exact window P clean hc ht a (.inr ⟨rfl,rfl⟩)
  clear z := clearing P clean hc z
  cleared := recycled P clean hu
  reset := FinalMarks.acquired C.final P clean rfl hc rfl
  unique := P.unique_clear (FinalMarks.winning C.final P clean) hs hu

end Lachesis.TopkMask.History.Tickets
#print axioms Lachesis.TopkMask.History.Tickets.timeline
