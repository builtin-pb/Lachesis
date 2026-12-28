import Kernels.AllReduceSglOneFence.Count

/-! # A sum's rounds, and the other ranks' launches

What a rank did before its sum of a call comes before every rank's rounds of that call (`before_rounds`), by way of the wait before them. And these come before all that a rank does after its sum (`after_rounds`): over the block's barrier, by its rank's own word, and by the word for all ranks. -/

namespace Lachesis.AllReduceSglOneFence
open Front Flow Exec

namespace Hist
open Host (pay due Sends Looks Leads Heads isSum)
variable {S : Launches} {h : Hist S} {t u : S.Thread} {e e' : h.E} {a b k n r : Nat} {x y : Ev (Option Nat × Loc)}

/-- **Every rank's sum has begun before every rank's rounds.** -/
theorem first_wait (he : h.At e t b n y) (s : isSum t) (big : 339 < b) (hr : r < 8) : ∃ w c l k x, h.At c w l k x ∧ 10 < l ∧ w.1.val = 24 * (t.1.val / 24) + 8 + r ∧ h.X.BasePath c e := by
  obtain ⟨v, v1, v2, v3⟩ := h.thread t.1 (c := t.2.1.val) (u := t.1.val % 8) (h.cta_lt t) ((show t.1.val % 8 < 512 by omega).trans_eq (ite_eq_left s).symm)
  have L : Leads v := ⟨by unfold Host.isSum; rw [v1]; exact s, by rw [v3, v1]⟩
  obtain ⟨g, hg, pg⟩ := beyond he s (m := 0) (by decide) big ⟨s, v1, v2⟩
  obtain ⟨p, hp⟩ := went_on (.enter L) hg (by decide) rfl (.inr ⟨rfl, by decide⟩)
  obtain ⟨w, c, l, k, x, hc, l10, wl, path, -⟩ := heard hp hr
  obtain ⟨-, _, hp⟩ := hp
  exact ⟨w, c, l, k, x, hc, l10, by rw [wl, v1], path.trans ((hp.path hg (.inl (by decide))).trans pg)⟩

/-- **What a rank did before its sum is seen by every rank's rounds of that call.** -/
theorem before_rounds (he : h.At e u a k x) (he' : h.At e' t b n y) (s : isSum t) (big : 339 < b) (lt : u.1.val < 24 * (t.1.val / 24) + 8 + u.1.val % 8) : h.X.Cause e e' := by
  obtain ⟨w', c, l, _, z, hc, l10, c1, pc⟩ := first_wait he' s big (r := u.1.val % 8) (by omega)
  obtain ⟨w, st, p, q⟩ := hands he hc (by omega) (by omega) (by omega)
  refine .inl ⟨?_, .inr ⟨e, ⟨e, .refl, .refl⟩, .inl he.plain.2, .inl ⟨he'.plain.2, .inr ⟨w, .inr st, p.along e, BasePath.along (q.trans pc) e⟩⟩⟩⟩
  rintro rfl
  obtain ⟨rfl, -⟩ := he.is he'
  unfold Host.isSum at s; omega

theorem ended_before (he' : h.At e' t b n y) (s : isSum t) (big : 339 < b) (lt : u.1.val < 24 * (t.1.val / 24) + 8 + u.1.val % 8) : h.X.Ended (fun _ => True) u := by
  obtain ⟨w', c, l, _, z, hc, l10, c1, -⟩ := first_wait he' s big (r := u.1.val % 8) (by omega)
  exact past hc l10 (by omega) (by omega)

/-- **Every rank's rounds of a call are seen by what a rank does after its sum.** -/
theorem after_rounds (he : h.At e t a k x) (s : isSum t) (small : a < far) (he' : h.At e' u b n y) (big : 10 < b) (lt : 24 * (t.1.val / 24) + 8 + u.1.val % 8 < u.1.val) : h.X.Cause e e' := by
  have a1 := sum_at s
  have fr : far = 2 ^ 40 := rfl
  have pc : pay 1 = far + 13 := rfl
  obtain ⟨v, V, vl⟩ := h.head (j := t.1.val / 24) (r := u.1.val % 8) (by omega) (by have := u.1.isLt; omega)
  obtain ⟨p, hp⟩ := went_on (.call V (c := 0) (by decide)) he' big (by omega) (.inl (by omega))
  obtain ⟨w, f, l, _, _, hf, l10, wl, path, o⟩ := heard hp (b := t.1.val % 8) (by omega)
  obtain ⟨W, l12⟩ := o.resolve_left (by simp [pay, far])
  obtain ⟨g, hg⟩ := went_on (.call W (c := 1) (by decide)) hf l10 rfl (.inr ⟨rfl, by omega⟩)
  obtain ⟨z, d, _, _, hd, z1, z2, p2⟩ := joined hg (h.toHost.block_lt t s)
  have e1 : z.1 = t.1 := z1.trans (Fin.ext (by omega))
  have p1 := cross he hd (m := 1) (by decide) small (show far < far + 11 by omega) ⟨by unfold Host.isSum; rw [e1]; exact s, e1.symm, z2.symm⟩
  obtain ⟨-, _, hg⟩ := hg
  have p3 := hg.path hf (.inl (by omega))
  obtain ⟨-, _, hp⟩ := hp
  obtain ⟨m, st, q1, q2⟩ := hands hp he' (by omega) (by omega) (by omega)
  refine .inl ⟨?_, .inr ⟨e, ⟨e, .refl, .refl⟩, .inl he.plain.2, .inl ⟨he'.plain.2, .inr ⟨m, .inr st, BasePath.along ((((p1.trans p2).trans p3).trans path).trans q1) e, BasePath.along q2 e⟩⟩⟩⟩
  rintro rfl
  obtain ⟨rfl, -⟩ := he.is he'
  omega

end Hist
end Lachesis.AllReduceSglOneFence
