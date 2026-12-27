import Kernels.AllReduceSglOneFence.Rounds

/-! # The word where its owner waits and all have come

If a rank has taken for a wait and is not past it, and every rank's arrivals up to that wait are there, then nothing is owed: the word's last value is at least 0 (`last_value`), and small, since nobody is two waits ahead. -/

namespace Lachesis.AllReduceSglOneFence
open Front Flow Exec

namespace Hist
open Host (base stop isSum Takes Arrives wordOf)
variable {S : Launches} {h : Hist S} {t u : S.Thread} {e e' z T : h.E} {a b k n q c : Nat} {x y : Ev (Option Nat × Loc)}

/-- The last change of the word has all others behind it. -/
theorem upto_last (hz : h.Step q c z) (last : ∀ w, h.X.Writes w → ∀ l ∈ cell q c, h.X.In w l → ¬h.X.co z w) (he : h.Step q c e) : e ∈ h.upto q c z := by
  refine mem_upto.2 ⟨he, or_iff_not_imp_left.2 fun ne => ?_⟩
  have cz : ((none, .heap (8 + q) (128 * c + 4 + 0)) : Option Nat × Loc) ∈ cell q c := List.mem_map.2 ⟨0, by simp, rfl⟩
  exact (h.ok.wf.co_total _ _ he.writes hz.writes ⟨_, he.in_ cz, hz.in_ cz⟩ ne).resolve_right (last _ he.writes _ cz (he.in_ cz))

/-- One of its changes is the word's last write. -/
theorem last_step (hq : q < 8) {T z0 : h.E} (hs : h.Step q c T) (i0 : h.X.IsInit z0) (l0 : h.X.In z0 (none, .heap (8 + q) (128 * c + 4 + 0))) :
    ∃ z, h.Step q c z ∧ ∀ w, h.X.Writes w → ∀ l ∈ cell q c, h.X.In w l → ¬h.X.co z w := by
  have cz : ((none, .heap (8 + q) (128 * c + 4 + 0)) : Option Nat × Loc) ∈ cell q c := List.mem_map.2 ⟨0, by simp, rfl⟩
  classical
  have ne {a w : h.E} (i : h.X.IsInit w) (s : h.Step q c a) : w ≠ a := by rintro rfl; obtain ⟨_, _, _, _, _, _, -, ev⟩ := s.ev; exact not_init_own ev i
  obtain ⟨z, zw, zl, last⟩ := last_write (G := h.X) (A := h.steps q c) h.ok (fun w hw hl => (word_writes hq cz hw hl).imp_right mem_steps.2) (fun a ha => ⟨(mem_steps.1 ha).writes, (mem_steps.1 ha).in_ cz⟩) i0 l0
  have zs : h.Step q c z := (word_writes hq cz zw zl).resolve_left fun i => last T hs.writes (hs.in_ cz) (h.ok.wf.co_init _ _ i hs.writes ⟨_, zl, hs.in_ cz⟩ (ne i hs))
  refine ⟨z, zs, fun w hw l hl hin co => ?_⟩
  rcases word_writes hq hl hw hin with i | s
  · exact h.ok.co_cycle co (h.ok.wf.co_init _ _ i zw ⟨l, hin, zs.in_ hl⟩ (ne i zs))
  · exact last w hw (s.in_ cz) co

/-- Where every rank's arrivals for `w` waits are there, so many have been counted. -/
theorem arrs_ge {w : Nat} (hz : h.Step q c z) (last : ∀ w, h.X.Writes w → ∀ l ∈ cell q c, h.X.In w l → ¬h.X.co z w) (all : ∀ i < w, ∀ b < 8, ∃ u n a, h.Arr u n a ∧ u.1.val % 8 = b ∧ On u q c ∧ index u n = i) :
    8 * w ≤ (h.arrs q c z).card := by
  classical
  choose u n a hA hb on ix using fun p : Fin w × Fin 8 => all p.1 p.1.isLt p.2 p.2.isLt
  have := Finset.card_le_card (s := Finset.univ.image a) (t := h.arrs q c z) fun e he => by
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 he
    have s := (hA p).step; rw [(on p).1, (on p).2] at s
    exact Finset.mem_filter.2 ⟨upto_last hz last s, _, _, hA p⟩
  rw [Finset.card_image_of_injective _ fun p p' e => ?_, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at this
  · omega
  · obtain ⟨g1, g2⟩ := (hA p).is (e ▸ hA p')
    exact Prod.ext (Fin.ext (by rw [← ix p, ← ix p', g1, g2])) (Fin.ext (by rw [← hb p, ← hb p', g1]))

/-- Nobody is two waits ahead of a rank that still waits. -/
theorem not_ahead (tk : h.Tk t k T) (np : ∀ p, ¬h.Pass t k p) (hc : t.2.1.val < 32) (hA : h.Arr u n e) (blk : u.2.1.val = t.2.1.val) : index u n < index t k + 2 := by
  have own {v : S.Thread} {m : Nat} {a : h.E} (hv : h.Arr v m a) (blk : v.2.1.val = t.2.1.val) (same : Same t v) : index v m ≤ index t k := by
    by_contra lt
    obtain ⟨p, hp, -⟩ := behind tk.2.1 tk.1 hv same blk.symm (by omega)
    exact np p hp
  by_contra lt
  -- `u`'s rank is past the wait before
  have su := hA.2.1.1
  have ul := u.1.isLt
  have ix : index t k + 1 < index u n := by omega
  obtain ⟨v, h1, A, h2, ⟨o1, o2⟩, h3⟩ := h.sum_thread (i := index t k + 1) (r := u.1.val % 8) (c := t.2.1) (v := u.1.val % 8) (by omega) hc (by omega) ((sum_launch su ix.le hA.1).trans_lt ul)
  obtain ⟨p, hp, -⟩ := behind ⟨A.1, by rw [o1, h2]⟩ (Nat.mod_lt _ (by decide)) hA h2 (o2.trans blk.symm) (by rw [h3]; exact ix)
  obtain ⟨w, a, ha, g1, g2, -⟩ := heard hp (o2 ▸ hc) (b := t.1.val % 8) (by omega)
  have := own ha (g2.trans o2) (show t.1.val % 8 = w.1.val % 8 by omega)
  have : index w ((index t k + 1) % 2) = index v ((index t k + 1) % 2) := by unfold index; omega
  omega

/-- **Where every rank's arrivals up to a wait are there and its owner has not passed it, nothing is owed.** -/
theorem last_value (tk : h.Tk t k T) (np : ∀ p, ¬h.Pass t k p) (hc : t.2.1.val < 32) (all : ∀ i ≤ index t k, ∀ b < 8, ∃ u n a, h.Arr u n a ∧ u.1.val % 8 = b ∧ On u (t.1.val % 8) t.2.1 ∧ index u n = i)
    (hz : h.Step (t.1.val % 8) t.2.1 z) (last : ∀ w, h.X.Writes w → ∀ l ∈ cell (t.1.val % 8) t.2.1, h.X.In w l → ¬h.X.co z w) : ∃ v < 2 ^ 31, h.X.wv z = .num v := by
  classical
  have K := takes_card hz tk (upto_last hz last tk.step) hc fun u n a hU _ blk same => by
    by_contra lt
    obtain ⟨p, hp, -⟩ := went_on tk.2.1 tk.1 hU.2.2 (base_big _) same.symm ((index_lt hU.2.1.1 tk.2.1.1 same.symm (by rw [hU.2.1.2, tk.2.1.2]; exact same.symm) blk.symm tk.1 hU.1 (by omega)).imp id fun ⟨e, k0, n1⟩ => ⟨e, by rw [k0, n1]; exact base_lt _ _ (by decide)⟩)
    exact np p hp
  have up : (h.arrs (t.1.val % 8) t.2.1 z).card < 8 * (index t k + 3) := by
    by_contra ge
    obtain ⟨a, ha, u, n, hA, o⟩ := someone (w := index t k + 2) (Nat.le_of_not_lt ge) (b := 0) (by decide)
    have := not_ahead tk np hc hA (((mem_upto.1 ha).1.on hA).2)
    omega
  have low := arrs_ge hz last (w := index t k + 1) fun i hi => all i (by omega)
  refine ⟨_, ?_, leaves_num (by omega) hc hz⟩
  rw [K]; omega

/-- **When all have ended the word is zero again**: eight arrivals and one take for each wait. -/
theorem still (en : ∀ t, h.X.Ended (fun _ => True) t) (hq : q < 8) (hc : c < 32) {z0 : h.E} (i0 : h.X.IsInit z0) (l0 : h.X.In z0 (none, .heap (8 + q) (128 * c + 4 + 0))) :
    ∃ z, h.Step q c z ∧ (∀ w, h.X.Writes w → ∀ l ∈ cell q c, h.X.In w l → ¬h.X.co z w) ∧ h.X.wv z = .num 0 := by
  obtain ⟨some, len⟩ := h.hc.calls
  have pos := List.length_pos_iff.2 some
  have all : ∀ i < 2 * h.C.sizes.length, ∀ b < 8, ∃ u n a, h.Arr u n a ∧ u.1.val % 8 = b ∧ On u q c ∧ index u n = i := fun i hi b hb => by
    obtain ⟨u, -, A, hr, on, ix⟩ := h.sum_thread (i := i) (r := b) (c := c) (v := q) hb hc hq (by omega)
    obtain ⟨a, ha⟩ := ended (en (Host.sender u (i % 2))) (Host.Line.mem _ _ (.arrive (Nat.mod_lt i Nat.two_pos) A rfl) (h.toHost.post_np _ A _)) (k := 0) rfl (List.mem_singleton_self _)
    exact ⟨u, _, a, ⟨Nat.mod_lt _ Nat.two_pos, A, _, ha⟩, hr, on, ix⟩
  obtain ⟨t, -, A, hr, ⟨o1, o2⟩, ix⟩ := h.sum_thread (i := 2 * h.C.sizes.length - 1) (r := q) (c := c) (v := q) hq hc hq (by omega)
  have T : Takes t := ⟨A.1, o1.trans hr.symm⟩
  have hk := Nat.mod_lt (2 * h.C.sizes.length - 1) Nat.two_pos
  obtain ⟨a, ha⟩ := ended (en t) (Host.Line.mem _ _ (.take hk T) (by unfold Host.base; split <;> simp [far])) (k := 0) rfl (List.mem_singleton_self _)
  have tk : h.Tk t _ a := ⟨hk, T, ha⟩
  have bound (u : S.Thread) (n : Nat) (hn : n < 2) : index u n < 2 * h.C.sizes.length := by have := u.1.isLt; unfold index; omega
  subst hr o2
  obtain ⟨z, zs, last⟩ := last_step hq tk.step i0 l0
  refine ⟨z, zs, last, ?_⟩
  have K := takes_card zs tk (upto_last zs last tk.step) hc fun u n _ hU _ _ _ => by have := bound u n hU.1; omega
  have low := arrs_ge zs last all
  have up := arrs_le (h := h) (s := z) (q := t.1.val % 8) (c := t.2.1) (V := Finset.range 8 ×ˢ Finset.range (2 * h.C.sizes.length)) fun _ _ u n hA => Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (bound u n hA.1)⟩
  rw [Finset.card_product, Finset.card_range, Finset.card_range] at up
  rw [leaves_num hq hc zs, K]
  congr 1; omega

end Hist
end Lachesis.AllReduceSglOneFence
