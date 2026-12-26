import Kernels.TopkMask.RangeAux
import Kernels.TopkMask.RangeCounter
import Kernels.TopkMask.PostEvents
import Kernels.TopkMask.RadixBinConflict

/-! # No global race, including a prefix stopped at a poll

An event in the counter word has GPU scope at either polling stage,
both kinds of increment and the final release. Histogram slots use
the schedule for this group. The first actual writer of a conflicting
pair witnesses that its launch has started. -/

namespace Lachesis.TopkMask.History
open Front Exec
set_option Elab.async false
variable {S : Launches} {H : History S} {t u : S.Thread} {e f : H.E}
    {op op' : Op Empty .thread} {n k m j : Nat}

theorem Trace.counter_scope (T : H.Trace t) (F : T.Finish)
    (he : H.X.ev e = .own t (t,n) k (.acc ⟨stateWord t 3080,op⟩)) :
    H.X.scope? e = some .gpu := by
  obtain ⟨lead,⟨i,u,a,⟨rfl,rfl⟩|⟨rfl,rfl|rfl⟩⟩|⟨rfl,⟨rfl,_⟩|⟨_,_,rfl⟩⟩⟩ := T.counter_pos F he
  · rw [scope?,acc?,he,(a.mark_at he).2]; rfl
  · rw [scope?,acc?,he,(a.test_at he).2]; rfl
  · rw [scope?,acc?,he,(a.poll_at he).2]; rfl
  · have eq := (T.exact_at he (T.reset_get (F.mark_get lead)) (y := F.markEvent) rfl).2
    rw [scope?,acc?,he,eq]; rfl
  · rw [scope?,acc?,he]; rfl

theorem counter_atomic (T : ∀ t, H.Trace t) (F : ∀ t, (T t).Finish)
    (hk : t.1 = u.1) (hg : t.2.1.val/3 = u.2.1.val/3)
    (he : H.X.ev e = .own t (t,n) k (.acc ⟨stateWord t 3080,op⟩))
    (hf : H.X.ev f = .own u (u,m) j (.acc ⟨stateWord u 3080,op'⟩)) :
    H.X.AtomicWith e f := by
  refine .inl (H.gpu_strong he hf hk ((T t).counter_scope (F t) he)
    ((T u).counter_scope (F u) hf) ?_)
  intro _ _
  simp only [Ev.fp,stateWord,hk,hg]

theorem global_safe (H : History S) (T : ∀ t, H.Trace t) (F : ∀ t, (T t).Finish)
    (timelines : ∀ κ, (∃ t : S.Thread, t.1 = κ ∧ ∃ e, H.X.thOf e = some t) →
      ∀ g < groups S.launches[κ].ℓ, ∀ u < 256, ∀ s < 3, ∃ n D, Radix.Timeline T F κ g u s n D)
    {l : Option Nat × Loc} (hg : H.X.space l = .global) : ¬H.X.RaceAt l := by
  by_cases state : ∃ b, l = (none,.heap 0 b)
  · obtain ⟨b,rfl⟩ := state
    intro race
    obtain ⟨t,v,e,f,o,n,k,m,j,op,op',hk,group,ne,align,_,he,hf,we,_,na,ef,fe⟩ :=
      H.state_conflict race
    by_cases small : o < 3072
    · have valid : t.2.1.val/3 < groups S.launches[t.1].ℓ := by have := H.cta t; omega
      have active : H.X.thOf e = some t := by rw [thOf,he]
      let u := (o%1024)/4
      let s := o/1024
      obtain ⟨_,_,line⟩ := timelines t.1 ⟨t,rfl,e,active⟩ _ valid
        u (by unfold u; omega) s (by unfold s; omega)
      have slot : o = 4*u+1024*s := by unfold u s; omega
      rw [slot] at he hf
      exact (line.no_conflict rfl hk.symm rfl group.symm he hf ne we).elim na (fun h => h.elim ef fe)
    by_cases count : o = 3080
    · subst o
      exact na (counter_atomic T F hk group he hf)
    · exact na (aux_atomic hk group he hf (Nat.le_of_not_lt small) count)
  · exact H.private_safe hg (fun b eq => state ⟨b,eq⟩)

end Lachesis.TopkMask.History
#print axioms Lachesis.TopkMask.History.global_safe
