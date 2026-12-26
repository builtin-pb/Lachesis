import Kernels.TopkMask.Stamp

/-! # The CTA barrier count at each leader's release

In a copy row there is only an opening signal. Its label, the four
additional digit labels of a selecting row and the exit label all
use the same conversion to a phase in the actual counter. -/

namespace Lachesis.TopkMask
open Front Exec Radix
set_option Elab.async false

namespace Sites
variable {l : KLaunch} {g i u : Nat}

noncomputable def beat (l : KLaunch) (g i u : Nat) := start l g i + delay l g i u

theorem label (hu : u < signals l g i) :
    meeting (ordinary l g) (5*i+u) = phase l g i + u := by
  have lt : u < 5 := by unfold signals at hu; split at hu <;> omega
  rw [meeting,show (5*i+u)/5 = i by omega,show (5*i+u)%5 = u by omega,phase]
  unfold signals at hu
  split_ifs at * <;> omega

theorem at_slot (hu : u < signals l g i) :
    Lane.barriersBefore (site l g) (slot l g i u) = beat l g i u := by
  rw [slot,within (delay_lt hu).le,beat]
  have lt : delay l g i u ≤ 105 := by
    unfold signals at hu
    unfold delay
    split_ifs at * <;> omega
  unfold elapsed
  omega

end Sites

namespace History.Trace
variable {S : Launches} {H : History S} {t : S.Thread} {T : H.Trace t} {F : T.Finish}
    {e : H.E} {i u m : Nat}

theorem Stamp.fence (stamp : Stamp F m e) (clean : ¬H.X.Failed)
    (hu : u < Sites.signals S.launches[t.1].ℓ (t.2.1.val/3) i)
    (hp : m = Sites.phase S.launches[t.1].ℓ (t.2.1.val/3) i + u) :
    ∃ f j, H.X.ev f = .own t (t,j) 0 (.fence (.thread .acqRel .gpu)) ∧
      H.X.po f e ∧ H.barIndex t j = Sites.beat S.launches[t.1].ℓ (t.2.1.val/3) i u := by
  cases stamp with
  | row p he =>
    obtain ⟨rfl,rfl⟩ := Sites.phase_inj p.valid hu hp
    obtain ⟨f,hf,po⟩ := p.marked_release he
    refine ⟨f,_,hf,po,?_⟩
    have seen := (p.mark_at he).1
    rw [T.clock clean (by omega) hf,p.clock,Sites.sites,Sites.at_slot p.valid]
  | exit lead he =>
    have zero : 0 < Sites.signals S.launches[t.1].ℓ (t.2.1.val/3) T.seq.count := by
      unfold Sites.signals; split <;> decide
    obtain ⟨rfl,rfl⟩ := Sites.phase_inj zero hu hp
    have get : T.seq.done[1]? = some (761,⟨[[.fence (.thread .acqRel .gpu)]],[]⟩) := by
      rw [F.eq,Reset.wrote,ite_eq_left lead]; rfl
    have seen := (T.exact_at (y := F.markEvent) he (T.reset_get (F.mark_get lead)) rfl).1
    obtain ⟨f,hf,po⟩ := T.prior seen he (.inl (show T.seq.endPos+1 < T.seq.endPos+2 by omega))
      (T.reset_get get) (k' := 0) (l := 0) rfl
    have wt : weight (T.seq.done.take 1) = 1 := by
      rw [F.eq]
      exact weight.bar t Site.last (T.seq.atRow T.seq.count).meets F.first
    have out : ¬assigned t T.seq.count < rows S.launches[t.1].ℓ :=
      fun h => Nat.lt_irrefl _ ((T.seq.valid_iff _).mpr h)
    unfold assigned at out
    refine ⟨f,_,hf,po,?_⟩
    rw [T.reset_clock clean (by omega) hf wt (by decide),Sites.beat,Sites.delay,ite_eq_right out]
    rfl

end History.Trace
end Lachesis.TopkMask
#print axioms Lachesis.TopkMask.History.Trace.Stamp.fence
