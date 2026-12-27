import Kernels.AllReduceSglOneFence.Count

/-! # A sum's rounds, and the other ranks' launches

What a rank did before its sum of a call comes before every rank's rounds of that call (`before_rounds`), and these come before all that a rank does after its sum (`after_rounds`): by way of the first wait, and of the second. -/

namespace Lachesis.AllReduceSglOneFence
open Front Flow Exec

namespace Hist
open Host (base stop isSum Takes Arrives wordOf)
variable {S : Launches} {h : Hist S} {t u : S.Thread} {e e' : h.E} {a b k n : Nat} {x y : Ev (Option Nat × Loc)}

/-- The thread of `t`'s launch and block that takes for the rank. -/
theorem taker (h : Hist S) (s : isSum t) : ∃ v : S.Thread, Takes v ∧ v.1 = t.1 ∧ v.2.1.val = t.2.1.val := by
  obtain ⟨v, h1, h2, h3⟩ := h.thread t.1 (c := t.2.1) (u := t.1.val % 8) (h.cta_lt t) ((show t.1.val % 8 < 512 by omega).trans_eq (ite_eq_left s).symm)
  exact ⟨v, ⟨by unfold Host.isSum; rw [h1]; exact s, by rw [h3, h1]⟩, h1, h2⟩

/-- **Every rank's publishing fence precedes every rank's rounds.** -/
theorem first_wait (he : h.At e t b n y) (s : isSum t) (big : 339 < b) {r : Nat} (hr : r < 8) : ∃ w c x, w.1.val = 24 * (t.1.val / 24) + 8 + r ∧ h.At c w 11 0 x ∧ h.X.BasePath c e := by
  obtain ⟨v, T, v1, v2⟩ := taker h s
  obtain ⟨g, hg, pg⟩ := beyond he s (m := 0) (by decide) big ⟨s, v1, v2⟩
  obtain ⟨p, hp, a', j', z, hz, le⟩ := went_on T (n := 0) (by decide) hg (by unfold gate; decide) rfl (.inr ⟨rfl, by unfold gate Host.base; decide⟩)
  obtain ⟨w, _, _, c1, _, c, hc, pc⟩ := heard hp (v2 ▸ h.toHost.block_lt _ s) hr
  exact ⟨Host.sender w 0, c, .fence (.thread .release .sys), by rw [Host.sender_launch, c1, v1], hc, pc.trans ((hz.path hg (.inl (le.trans_lt (by unfold gate Host.base; decide)))).trans pg)⟩

/-- **What a rank did before its sum is seen by every rank's rounds of that call.** -/
theorem before_rounds (he : h.At e u a k x) (he' : h.At e' t b n y) (s : isSum t) (big : 339 < b) (lt : u.1.val < 24 * (t.1.val / 24) + 8 + u.1.val % 8) : h.X.Cause e e' := by
  obtain ⟨w', c, z, c1, hc, pc⟩ := first_wait he' s big (r := u.1.val % 8) (by omega)
  obtain ⟨w, st, p, q⟩ := hands he hc (by decide) (by omega) (by omega)
  refine .inl ⟨?_, .inr ⟨e, ⟨e, .refl, .refl⟩, .inl he.plain.2, .inl ⟨he'.plain.2, .inr ⟨w, .inr st, p.along e, BasePath.along (q.trans pc) e⟩⟩⟩⟩
  rintro rfl
  obtain ⟨rfl, -⟩ := he.is he'
  unfold Host.isSum at s; omega

theorem ended_before (he' : h.At e' t b n y) (s : isSum t) (big : 339 < b) (lt : u.1.val < 24 * (t.1.val / 24) + 8 + u.1.val % 8) : h.X.Ended (fun _ => True) u := by
  obtain ⟨w', c, z, c1, hc, -⟩ := first_wait he' s big (r := u.1.val % 8) (by omega)
  exact past hc (by decide) (by omega) (by omega)

/-- **Every rank's rounds of a call are seen by what a rank does after its sum.** -/
theorem after_rounds (he : h.At e t a k x) (s : isSum t) (small : a < far) (he' : h.At e' u b n y) (big : 10 < b) (lt : 24 * (t.1.val / 24) + 8 + u.1.val % 8 < u.1.val) : h.X.Cause e e' := by
  have cb := h.toHost.block_lt _ s
  obtain ⟨v, v1, A, v3, ⟨v4, v5⟩, -⟩ := h.sum_thread (i := 2 * (t.1.val / 24)) (r := u.1.val % 8) (c := t.2.1) (v := u.1.val % 8) (by omega) cb (by omega) (by have := u.1.isLt; omega)
  have T : Takes v := ⟨A.1, by rw [v4, v3]⟩
  have l : v.1.val < u.1.val := by omega
  obtain ⟨p, hp, a', j', z, hz, le⟩ := went_on T (n := 1) (by decide) he' big v3 (.inl l)
  obtain ⟨w', c, ⟨-, A', v', hc⟩, c1, c2, f, hf, pc⟩ := heard hp (v5 ▸ cb) (b := t.1.val % 8) (by omega)
  obtain rfl : f = c := hf
  simp only [Host.sender, Host.post, show ¬ (1 : Nat) = 0 by decide, ite_false] at hc
  have w1 : w'.1 = t.1 := Fin.ext (by unfold Host.isSum at s; omega)
  have p1 := cross he hc (m := 1) (by decide) small (by unfold gate Host.base; simp) ⟨A'.1, w1.symm, (c2.trans v5).symm⟩
  obtain ⟨w, st, q1, q2⟩ := hands hz he' (by omega) l v3
  refine .inl ⟨?_, .inr ⟨e, ⟨e, .refl, .refl⟩, .inl he.plain.2, .inl ⟨he'.plain.2, .inr ⟨w, .inr st, BasePath.along ((p1.trans pc).trans q1) e, BasePath.along q2 e⟩⟩⟩⟩
  rintro rfl
  obtain ⟨rfl, -⟩ := he.is he'
  unfold Host.isSum at s; omega

end Hist
end Lachesis.AllReduceSglOneFence
