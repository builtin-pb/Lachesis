import Kernels.AllReduceSglOneFence.Races

/-! # Every number that is read has been written

A round reads what the call's copies in have left in the workspaces, a copy out what its call has; and a copy in the summands, which are there from the start or a copy out of an earlier call has written them (`given`). -/

namespace Lachesis.AllReduceSglOneFence
open Front Flow Exec

namespace Hist
open Host (base stop isSum Takes Arrives wordOf)
variable {S : Launches} {h : Hist S} {t u : S.Thread} {e e' : h.E} {a b k n m i j : Nat} {x y : Ev (Option Nat × Loc)}

theorem size_call {κ κ' : Nat} (e : κ / 24 = κ' / 24) : h.size κ = h.size κ' := by unfold Host.size; rw [e]

/-- The thread that copies a byte. -/
theorem copier (h : Hist S) (κ : Fin S.launches.length) (s : κ.val % 24 / 8 ≠ 1) (hb : b < h.size κ) : ∃ u : S.Thread, u.1 = κ ∧ ¬isSum u ∧ Host.number u = b / 32 := by
  have sz := (h.size_ok κ).2.1
  obtain ⟨u, h1, h2, h3⟩ := h.thread κ (c := b / 32 / 128) (u := b / 32 % 128) (by unfold Host.blocks; rw [ite_eq_right s]; omega) (by unfold Host.threads; rw [ite_eq_right s]; omega)
  subst h1
  refine ⟨u, rfl, s, ?_⟩
  unfold Host.number Host.threads
  rw [h2, h3, ite_eq_right s]; omega

/-- **A copy that has ended has written every byte.** -/
theorem put_at (κ : Fin S.launches.length) (s : κ.val % 24 / 8 ≠ 1) (hb : b < h.size κ) (en : ∀ u : S.Thread, u.1 = κ → h.X.Ended (fun _ => True) u) :
    ∃ u e x, u.1 = κ ∧ h.At e u 13 0 x ∧ h.X.In e (none, .heap (to_ h.toHost u) b) ∧ h.X.Writes e := by
  obtain ⟨u, rfl, s', nu⟩ := h.copier κ s hb
  have sz := (h.size_ok u.1).2.1
  obtain ⟨e, he⟩ := ended (en u rfl) ((Host.Line.put s' (by omega)).mem _ _ (by simp [far])) (k := 0) rfl (List.mem_map.2 ⟨b % 32 / 8, List.mem_range.2 (by omega), rfl⟩)
  refine ⟨u, e, _, rfl, he, ?_, by have := he.ev; simp [Writes, acc?, this, Op.writes]⟩
  rw [In, fp_mem he rfl, mem_bytes]
  exact ⟨(memory_target _ u).symm, by omega, by omega⟩

/-- **A byte that is read is there from the start, or has been written.** -/
theorem fed (he : h.At e t a k x) (hl : h.X.In e (none, .heap m b)) (data : m < 8 ∨ 16 ≤ m) (hr : h.X.Reads e) :
    (S.init m b).isSome ∨ ∃ w, ¬h.X.IsInit w ∧ h.X.Writes w ∧ h.X.In w (none, .heap m b) ∧ w ≠ e ∧ h.X.Cause w e := by
  have f : far = 2 ^ 40 := rfl
  have no {i w off : Nat} {v : Nat → Nat} (l : Puts t i w off b v x) : False := by
    rw [Puts] at l; subst l; have := he.ev; simp [Exec.Reads, acc?, this, Op.reads] at hr
  have len := h.hc.calls.2
  have tl := t.1.isLt
  have ne {w : h.E} {u : S.Thread} {y} (hw : h.At w u 13 0 y) (lt : u.1.val < t.1.val) : w ≠ e := by
    rintro rfl; obtain ⟨rfl, -⟩ := hw.is he; omega
  rcases he.uses hl with ⟨i, s, hi, hm, b1, b2, rfl, ⟨rfl, l⟩ | ⟨-, l⟩⟩ | ⟨⟨_, _, ⟨-, hu⟩, -⟩, hm, -⟩ | ⟨s, hn, b1, b2, rfl, ⟨rfl, hm, l⟩ | ⟨-, -, l⟩⟩
  · have := tile_lt hi
    unfold Host.isSum at s
    obtain ⟨u, w, y, hu, hw, w1, w2⟩ := put_at (h := h) ⟨24 * (t.1.val / 24) + m, by omega⟩ (by simp; omega) (b := b) ((show b < h.size t.1 by omega).trans_eq (size_call (by simp only; omega))) fun u hu => ended_before he s (by omega) (by rw [hu]; simp; omega)
    have hu := congrArg Fin.val hu; simp only at hu
    have tm : to_ h.toHost u = m := by unfold to_; rw [ite_eq_left (by omega)]; omega
    rw [tm] at w1
    exact .inr ⟨w, not_init_own hw.ev, w2, w1, ne hw (by omega), before_rounds hw he s (by omega) (by omega)⟩
  · exact (no l).elim
  · omega
  · unfold Host.isSum at s
    have sz := (h.size_ok t.1).2.1
    by_cases first : t.1.val % 24 / 8 = 0
    · have hm' : m = h.C.input (t.1.val / 24) (t.1.val % 8) := by rw [hm]; unfold from_; rw [ite_eq_left first]
      rcases h.hc.given _ _ (h.size_get t.1) _ (show t.1.val % 8 < 8 by omega) b (by omega) with g | ⟨i, m', lt, hs, ho, hb⟩
      · exact .inl (hm' ▸ g)
      have hi := (List.getElem?_eq_some_iff.1 hs).1
      have es : h.size (24 * i + 16 + t.1.val % 8) = m' := by unfold Host.size; rw [show (24 * i + 16 + t.1.val % 8) / 24 = i by omega, List.getD_eq_getElem?_getD, hs]; rfl
      obtain ⟨u, w, y, hu, hw, w1, w2⟩ := put_at (h := h) ⟨24 * i + 16 + t.1.val % 8, by omega⟩ (by simp; omega) (b := b) (by simp only [es]; exact hb) fun u hu => past he (by omega) (by rw [hu]; simp; omega) (by rw [hu]; simp; omega)
      have hu := congrArg Fin.val hu; simp only at hu
      have tm : to_ h.toHost u = m := by unfold to_; rw [ite_eq_right (by omega), show u.1.val / 24 = i by omega, show u.1.val % 8 = t.1.val % 8 by omega, ho, hm']
      rw [tm] at w1
      exact .inr ⟨w, not_init_own hw.ev, w2, w1, ne hw (by omega), seen hw.thOf he (by omega) (by omega) (by omega)⟩
    · have hm' : m = t.1.val % 8 := by rw [hm]; unfold from_; rw [ite_eq_right first]
      obtain ⟨u, w, y, hu, hw, w1, w2⟩ := put_at (h := h) ⟨24 * (t.1.val / 24) + t.1.val % 8, by omega⟩ (by simp; omega) (b := b) ((show b < h.size t.1 by omega).trans_eq (size_call (by simp only; omega))) fun u hu => past he (by omega) (by rw [hu]; simp; omega) (by rw [hu]; simp; omega)
      have hu := congrArg Fin.val hu; simp only at hu
      have tm : to_ h.toHost u = m := by unfold to_; rw [ite_eq_left (by omega)]; omega
      rw [tm] at w1
      exact .inr ⟨w, not_init_own hw.ev, w2, w1, ne hw (by omega), seen hw.thOf he (by omega) (by omega) (by omega)⟩
  · exact (no l).elim

end Hist
end Lachesis.AllReduceSglOneFence
