import Kernels.GemmListener.GoesOver
import Kernels.GemmListener.GoesWord

/-! # Nothing is stuck for good -/

namespace Lachesis.GemmListener
open Front Exec World

variable {k : KLaunch} {d : KDecoded} {E : Type}

/-- **Whatever waits last on the lists can go on**: of the waits of a stall, one has its answer, the one with the least time. -/
theorem goes {D : E → Prop} {G : Exec (ids (Thread k) Nat Nat Loc) E} {W : World k d {e // D e}} (R : W.Right) (S : W.Stall G) : ∃ b, G.WaitsAt D b ∧ ¬G.Blocked D W.H b := by
  classical
  obtain ⟨t, i, x, j, a, b, h⟩ := least S
  refine ⟨b, h.waits, ?_⟩
  have hb := blocks_own h.ev h.waits.2.1
  rcases id h.what with ⟨r, n, hc, hn⟩ | ⟨hm, ⟨s, v, rfl⟩, -⟩
  · obtain ⟨m', hd⟩ := hc.did
    rcases hd.stops hc.ptr hn hb with ⟨o, q, rd, s, v, ha, rfl⟩ | ⟨z, hl, hz⟩
    · exact (h.wait_goes R S ha).not_blocked
    have ht := hd.touch hc.ptr hn hz hl
    generalize ha : x.act = act at ht
    generalize hy : Ev.acc a = y at ht
    cases ht with
    | inst => cases hy
    | come | cluA | barA | putE | putO | give | free => cases hy; cases hb
    | heard hm hs =>
      cases hy
      rcases hs with rfl | ⟨rfl, rfl⟩
      · exact (h.meet_goes R S (by rw [ha]; exact hm)).not_blocked
      · exact (h.last_goes R S ha).not_blocked
    | cluW => cases hy; exact (h.round_goes R S ha).not_blocked
    | barW =>
      cases hy
      rw [ha] at hd
      have h0 := hc.ptr
      have hr := hc.rec_
      generalize W.told t i = q0 at hd h0
      generalize W.told t (i + 1) = q1 at hd
      cases hd with
      | barSync =>
        rcases n with _ | n <;> simp [met] at hn
        obtain ⟨hp, hv⟩ := hn
        subst hp
        exact (h.bar_goes R S ha hr rfl).not_blocked
      | bad => rcases n with _ | n <;> simp at hn
      | loose hp => exact absurd h0 hp
    | grant hl0 hr => cases hy; exact (h.toHalt.grant_goes R S ha hl0 hr rfl).not_blocked
    | look hl0 hr hj => cases hy; exact h.hand_goes R S ha hl0 ((pair_place W t).1 hr).symm (.inl ⟨hr, rfl, hj⟩)
    | take hl0 hr => cases hy; exact h.hand_goes R S ha hl0 ((pair_place W t).2 hr).symm (.inr ⟨hr, rfl, rfl⟩)
    | given => cases hy; exact (h.give_goes R S ha).not_blocked
    | freed => cases hy; exact (h.free_goes R S ha).not_blocked
  · exact (h.meet_goes R S hm).not_blocked
end Lachesis.GemmListener
