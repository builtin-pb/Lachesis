import Kernels.TopkMask.TicketGroup
import Kernels.TopkMask.SignalFence
import Kernels.TopkMask.LaneReached
import Kernels.TopkMask.LaneCause

/-! # Reaching a meeting forces a release in every block

The counter supplies all three marks. Recovering the leader's fence
in the thread script then locates the CTA barrier that carries the
specified bin operation to that fence. -/

namespace Lachesis.TopkMask.History.Tickets
open Front Exec Radix
set_option Elab.async false

variable {S : Launches} {H : History S} {T : ∀ t, H.Trace t} {F : ∀ t, (T t).Finish}
    {κ : Fin S.launches.length} {g i u b j k o state : Nat} {t : S.Thread} {e : H.E}
    {op : Op Empty .thread} {C : Tickets T F κ g}
    (P : H.Group κ (rawCounter κ.val g) (counter g) C.marks C.phase C.cta (C.last+1))
    (clean : ¬H.X.Failed)


include clean in
theorem released (hb : b < 3) (hu : u < Sites.signals S.launches[κ].ℓ g i)
    (got : (P.schedule (Sites.ordinary S.launches[κ].ℓ g) (some state)).Reached (5*i+u)) :
    ∃ v : S.Thread, ∃ f n, v.1 = κ ∧ v.2.1.val = 3*g+b ∧
      H.X.ev f = .own v (v,n) 0 (.fence (.thread .acqRel .gpu)) ∧
      (P.schedule (Sites.ordinary S.launches[κ].ℓ g) (some state)).release (5*i+u) f ∧ H.barIndex v n = Sites.beat S.launches[κ].ℓ g i u := by
  obtain ⟨a,ha,_,phase,block⟩ := (P.meetings.marks H.ok).heard (P.reached got)
    (Nat.lt_succ_self _) hb
  obtain ⟨v,hk,hg,s,hb'⟩ := C.mem a ha
  have eq : S.launches[v.1].ℓ = S.launches[κ].ℓ := congrArg (fun q : Fin S.launches.length => S.launches[q].ℓ) hk
  have hv : u < Sites.signals S.launches[v.1].ℓ (v.2.1.val/3) i := by rwa [hg,eq]
  obtain ⟨f,n,hf,po,time⟩ := s.fence clean hv (by rw [hg,eq,phase,Sites.label hu])
  obtain ⟨_,ret,mark⟩ := s.mark
  rw [raw_eq hk hg] at mark
  rw [hg,eq] at time
  exact ⟨v,f,n,hk,by omega,hf,⟨a,ha,phase,v,hk,_,_,ret,hf,mark,po⟩,time⟩

include clean in
theorem publish (hc : Call state κ.val S.launches[κ]) (hk : t.1 = κ) (hg : t.2.1.val/3 = g)
    (he : H.X.ev e = .own t (t,j) k (.acc ⟨stateWord t o,op⟩)) (no : ¬H.barAt t j)
    (hu : u < Sites.signals S.launches[κ].ℓ g i) (lt : H.barIndex t j < Sites.beat S.launches[κ].ℓ g i u)
    (got : (P.schedule (Sites.ordinary S.launches[κ].ℓ g) (some state)).Reached (5*i+u)) : (P.schedule (Sites.ordinary S.launches[κ].ℓ g) (some state)).Published (5*i+u) e := by
  obtain ⟨v,f,n,hv,hb,hf,rel,time⟩ :=
    released P clean (b := t.2.1.val%3) (by omega) hu got
  have call : Call state t.1.val S.launches[t.1] := by obtain rfl := hk; exact hc
  obtain ⟨basic,proxy⟩ := state_basic he
  refine ⟨proxy,state_address call he,_,le_rfl,f,rel,?_⟩
  exact H.bar_path he hf (hk.trans hv.symm) (by omega) (lt.trans_eq time.symm) no basic

end Lachesis.TopkMask.History.Tickets
#print axioms Lachesis.TopkMask.History.Tickets.publish
