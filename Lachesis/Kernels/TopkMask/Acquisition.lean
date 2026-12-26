import Kernels.TopkMask.TicketGroup
import Kernels.TopkMask.SignalFence
import Kernels.TopkMask.LaneCause

/-! # Acquiring a meeting before a later bin operation in the CTA -/

namespace Lachesis.TopkMask.History.Tickets
open Front Exec Radix
set_option Elab.async false

variable {S : Launches} {H : History S} {T : ∀ t, H.Trace t} {F : ∀ t, (T t).Finish}
    {κ : Fin S.launches.length} {g i u b j k o state : Nat} {t : S.Thread} {e : H.E}
    {op : Op Empty .thread} {C : Tickets T F κ g}
    (P : H.Group κ (rawCounter κ.val g) (counter g) C.marks C.phase C.cta (C.last+1))
    (clean : ¬H.X.Failed)


include clean in
theorem acquire (hc : Call state κ.val S.launches[κ]) (hk : t.1 = κ) (hg : t.2.1.val/3 = g)
    (he : H.X.ev e = .own t (t,j) k (.acc ⟨stateWord t o,op⟩))
    (live : i < C.rows) (hu : u < Sites.signals S.launches[κ].ℓ g i) (lt : Sites.beat S.launches[κ].ℓ g i u < H.barIndex t j) :
    (P.schedule (Sites.ordinary S.launches[κ].ℓ g) (some state)).Acquired (5*i+u) e := by
  obtain ⟨v,hv,hb,lead⟩ := H.leader_exists t
  have vk := hv.trans hk
  have vg := (congrArg (·/3) hb).trans hg
  have eq : S.launches[v.1].ℓ = S.launches[κ].ℓ := congrArg (fun q : Fin S.launches.length => S.launches[q].ℓ) vk
  obtain ⟨a⟩ := (T v).reached he hv hb lt
  have hi : i < (T v).seq.count := by rwa [C.count v vk vg]
  have known : (T v).Knows (i+1) := by
    intro r hr
    apply a.limits clean (by omega)
    rw [vg,eq]
    exact ((Sites.start_strict _ _).monotone (show r ≤ i by omega)).trans (Nat.le_add_right _ _)
  obtain ⟨p⟩ := known.post lead hi (u := u) (by rwa [vg,eq])
  have clock : Lane.barriersBefore (Sites.sites v) (weight ((T v).seq.full.take (p.index+2))) =
      Sites.beat S.launches[κ].ℓ g i u := by
    rw [p.third_clock,Sites.sites,Sites.at_slot p.valid]
    exact congrArg₂ (fun l g => Sites.beat l g i u) eq vg
  have less := a.prior clean clock.le p.third Lane.Quiet.waiting
  obtain ⟨f,hf,_⟩ := p.poll_before a.event a.seen less
  have polled := Trace.Post.polls hf vk vg
  have phase : p.phase = meeting (Sites.ordinary S.launches[κ].ℓ g) (5*i+u) := by
    rw [Trace.Post.phase,vg,eq,Sites.label hu]
  rw [phase] at polled
  have call : Call state t.1.val S.launches[t.1] := by obtain rfl := hk; exact hc
  obtain ⟨basic,proxy⟩ := state_basic he
  refine ⟨proxy,state_address call he,_,le_rfl,f,Or.inl polled,?_⟩
  have seen := less.trans a.seen
  have no := (T v).not_bar seen p.third Lane.Quiet.waiting
  unfold Trace.Post.Polled Trace.Post.pollEvent at hf
  exact H.bar_path hf he hv hb (by rw [(T v).clock clean seen hf,clock]; exact lt)
    no (state_basic hf).1 basic

end Lachesis.TopkMask.History.Tickets
#print axioms Lachesis.TopkMask.History.Tickets.acquire
