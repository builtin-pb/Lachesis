import Kernels.AllReduceSglOneFence.Rounds

/-! # The word where a rank waits and all have come

If a thread has not passed its wait, and every arrival up to those that it waits for is there, then the word's last value is what the wait is for, or more (`last_value`): the rank has taken for all calls before and for none since, and nobody is two calls ahead. -/

namespace Lachesis.AllReduceSglOneFence
open Front Flow Exec

namespace Hist
open Host (pay due Sends Looks Leads Heads isSum slot nums want)
variable {S : Launches} {h : Hist S} {t u : S.Thread} {e e' z T : h.E} {a b i k l n q c θ : Nat} {x y : Ev (Option Nat × Loc)}

/-- The last change of the word has all others behind it. -/
theorem upto_last (hz : h.Step q c z) (last : ∀ w, h.X.Writes w → ∀ l ∈ cell q c, h.X.In w l → ¬h.X.co z w) (he : h.Step q c e) : e ∈ h.upto q c z := by
  refine mem_upto.2 ⟨he, or_iff_not_imp_left.2 fun ne => ?_⟩
  exact (h.ok.wf.co_total _ _ he.writes hz.writes (he.overlap hz) ne).resolve_right (last _ he.writes _ cell_zero (he.in_ cell_zero))

/-- One of its changes is the word's last write. -/
theorem last_step (hq : q < 8) {T z0 : h.E} (hs : h.Step q c T) (i0 : h.X.IsInit z0) (l0 : h.X.In z0 (none, .heap (8 + q) (128 * c + 4 + 0))) :
    ∃ z, h.Step q c z ∧ ∀ w, h.X.Writes w → ∀ l ∈ cell q c, h.X.In w l → ¬h.X.co z w := by
  classical
  have ne {a w : h.E} (i : h.X.IsInit w) (s : h.Step q c a) : w ≠ a := by rintro rfl; obtain ⟨_, _, _, _, _, -, -, -, ev⟩ := s.ev; exact not_init_own ev.ev i
  obtain ⟨z, zw, zl, last⟩ := last_write (G := h.X) (A := h.steps q c) h.ok (fun w hw hl => (word_writes hq cell_zero hw hl).imp_right mem_steps.2) (fun a ha => ⟨(mem_steps.1 ha).writes, (mem_steps.1 ha).in_ cell_zero⟩) i0 l0
  have zs : h.Step q c z := (word_writes hq cell_zero zw zl).resolve_left fun i => last T hs.writes (hs.in_ cell_zero) (h.ok.wf.co_init _ _ i hs.writes ⟨_, zl, hs.in_ cell_zero⟩ (ne i hs))
  refine ⟨z, zs, fun w hw l hl hin co => ?_⟩
  rcases word_writes hq hl hw hin with i | s
  · exact h.ok.co_cycle co (h.ok.wf.co_init _ _ i zw ⟨l, hin, zs.in_ hl⟩ (ne i zs))
  · exact last w hw (s.in_ cell_zero) co

/-- Who takes from a word has every block of its rank's launch past its first wait. -/
theorem entered (H : Heads u) (he : h.At e u (pay c) k x) (same : t.1 = u.1) (s : isSum t) : ∃ f k x, h.At f t 339 k x := by
  have fr : far = 2 ^ 40 := rfl
  obtain ⟨p, hp⟩ := went_on (.call H (c := 1) (by decide)) he (by unfold pay; split <;> omega) rfl (.inr ⟨rfl, by unfold pay; split <;> split <;> omega⟩)
  obtain ⟨w, f, _, _, hf, w1, w2, -⟩ := joined hp (h.toHost.block_lt t s)
  have e1 : w.1 = t.1 := w1.trans same.symm
  obtain ⟨g, hg, -⟩ := beyond hf (by unfold Host.isSum; rw [e1]; exact s) (m := 0) (by decide) (show 339 < far + 11 by omega) (t := t) ⟨by unfold Host.isSum; rw [e1]; exact s, e1.symm, w2.symm⟩
  exact ⟨g, _, _, hg⟩

/-- **Where all that a thread waits for is there and it has not passed, the word is not short.** -/
theorem last_value (d : Looks t a c θ) (he : h.At e t a k x) (np : ∀ p, ¬h.Pass t a c θ p) (all : ∀ i b, i < t.1.val / 24 ∧ b ∈ nums (t.1.val % 8) c ∨ i = t.1.val / 24 ∧ b ∈ want (t.1.val % 8) c θ → ∃ e, h.Comes (t.1.val % 8) c i b e)
    (hz : h.Step (t.1.val % 8) c z) (last : ∀ w, h.X.Writes w → ∀ l ∈ cell (t.1.val % 8) c, h.X.In w l → ¬h.X.co z w) : ∃ v < 2 ^ 32, θ ≤ v ∧ h.X.wv z = .num v := by
  classical
  have fr : far = 2 ^ 40 := rfl
  have hc := d.isSum.2
  have s := d.isSum.1.1
  have a1 := sum_at s
  have q8 : t.1.val % 8 < 8 := by omega
  -- nothing is there that comes after the wait
  have no {u : S.Thread} {f : h.E} {l k x} (hf : h.At f u l k x) (big : 10 < l) (same : t.1.val % 8 = u.1.val % 8) : ¬(t.1.val < u.1.val ∨ t = u ∧ a < l) := fun lt => let ⟨p, hp⟩ := went_on d hf big same lt; np p hp
  have K1 := tks_le (h := h) (q := t.1.val % 8) (c := c) (s := z) (n := t.1.val / 24) fun e _ i hT => by
    obtain ⟨u, rfl, H, r, _, _, -, hu⟩ := hT
    have a2 := sum_at H.1.1
    by_contra ge
    have big : 10 < pay c := by unfold pay; split <;> omega
    by_cases eq : t.1.val = u.1.val
    · rcases d.kind with ⟨rfl, -⟩ | ⟨-, -, T⟩
      · obtain ⟨f, _, _, hf⟩ := entered H hu (Fin.ext eq) s
        exact no hf (by decide) rfl (.inr ⟨rfl, by decide⟩)
      · exact no hu big r.symm (.inr ⟨heads_eq T H eq, d.lt.2.1⟩)
    · exact no hu big r.symm (.inl (by omega))
  have K2 := tks_ge (h := h) (q := t.1.val % 8) (c := c) (s := z) (n := t.1.val / 24) fun i hi => let ⟨T, hT⟩ := took he d.lt.1 s hc hi; ⟨T, upto_last hz last hT.step, hT⟩
  have A1 := arrs_le (h := h) (q := t.1.val % 8) (c := c) (s := z) (V := Finset.range (t.1.val / 24 + 2) ×ˢ nums (t.1.val % 8) c) fun e _ i b hA => by
    refine Finset.mem_product.2 ⟨Finset.mem_range.2 ?_, hA.mem⟩
    obtain ⟨u, l, rfl, -, _, _, dd, hu⟩ := hA
    have a2 := sum_at dd.kind.1
    by_contra ge
    have l10 : 10 < l := by rcases dd.kind.2 with ⟨-, ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ | ⟨ne, -⟩ <;> first | exact absurd rfl ne | omega
    by_cases z0 : c = 0
    · subst z0
      obtain ⟨w, W, wl⟩ := h.head (j := t.1.val / 24 + 1) (r := u.1.val % 8) (by omega) (by have := u.1.isLt; omega)
      obtain ⟨p, hp⟩ := went_on (.call W (c := 0) (by decide)) hu l10 (by omega) (.inl (by omega))
      obtain ⟨v, f, _, _, _, hf, big, vl, -⟩ := heard hp q8
      exact no hf big (by omega) (.inl (by omega))
    · have := dd.own z0
      exact no hu l10 this.symm (.inl (by omega))
  have A2 := arrs_ge (h := h) (q := t.1.val % 8) (c := c) (s := z) (V := Finset.range (t.1.val / 24) ×ˢ nums (t.1.val % 8) c ∪ {t.1.val / 24} ×ˢ want (t.1.val % 8) c θ) fun i b m => by
    simp only [Finset.mem_union, Finset.mem_product, Finset.mem_range, Finset.mem_singleton] at m
    obtain ⟨e, hA⟩ := all i b m
    exact ⟨e, upto_last hz last hA.step, hA⟩
  rw [Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun p m m' => Nat.ne_of_lt (Finset.mem_range.1 (Finset.mem_product.1 m).1) (Finset.mem_singleton.1 (Finset.mem_product.1 m').1))] at A2
  simp only [Finset.card_product, Finset.card_range, Finset.card_singleton, Host.card_nums q8, (Host.card_want q8 d).1] at A1 A2
  refine ⟨_, Nat.mod_lt _ (by decide), ?_, leaves_num q8 hz⟩
  rw [Nat.le_antisymm K1 K2]
  have len := t.1.isLt
  rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl <;> simp only [due] at * <;> simp at * <;> omega

/-- Arrival `b` of call `i`: who makes it, and where. -/
theorem sender (h : Hist S) (hq : q < 8) (hc : c < 2) (hi : 24 * i + 16 ≤ S.launches.length) (hb : b ∈ nums q c) : ∃ (u : S.Thread) (l : Nat) (ord : Wr), u.1.val / 24 = i ∧ isSum u ∧ slot u l c = b ∧ Sends u l q c ord 1 := by
  have fr : far = 2 ^ 40 := rfl
  rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl <;> simp only [nums, ite_true, Nat.one_ne_zero, ite_false, Finset.mem_erase, Finset.mem_range] at hb
  · by_cases l : b < 8
    · obtain ⟨u, s, h1, h2, h3⟩ := h.sum_thread (j := i) l (c := 0) (v := q) (by decide) (by omega) (by omega)
      subst h3
      exact ⟨u, 21, _, by omega, s, by simp [slot]; omega, .enter s h2 (by omega) (by omega)⟩
    · obtain ⟨u, U, h1⟩ := h.head (j := i) (r := b - 8) (by omega) (by omega)
      exact ⟨u, _, _, by omega, U.1.1, by simp only [slot, ite_true]; rw [ite_eq_right (by omega)]; omega, .tell U hq⟩
  · obtain ⟨u, s, h1, h2, h3⟩ := h.sum_thread (j := i) hq (c := b) (v := q) hb (by omega) (by omega)
    obtain rfl : u.1.val % 8 = q := by omega
    exact ⟨u, _, _, by omega, s, by simp [slot, h2], .done ⟨s, by omega⟩⟩

/-- **When all have ended the words are zero again**: each call has taken what it brought. -/
theorem still (en : ∀ t, h.X.Ended (fun _ => True) t) (hq : q < 8) (hc : c < 2) {z0 : h.E} (i0 : h.X.IsInit z0) (l0 : h.X.In z0 (none, .heap (8 + q) (128 * c + 4 + 0))) :
    ∃ z, h.Step q c z ∧ (∀ w, h.X.Writes w → ∀ l ∈ cell q c, h.X.In w l → ¬h.X.co z w) ∧ h.X.wv z = .num 0 := by
  obtain ⟨some, len⟩ := h.hc.calls
  have pos := List.length_pos_iff.2 some
  have come : ∀ i < h.C.sizes.length, ∀ b ∈ nums q c, ∃ e, h.Comes q c i b e := fun i hi b hb => by
    obtain ⟨u, l, _, ui, -, sl, d⟩ := h.sender hq hc (i := i) (by omega) hb
    obtain ⟨e, he⟩ := ended (en u) (d.mem h.toHost) (k := 0) rfl (List.mem_singleton_self _)
    exact ⟨e, u, l, ui, sl, _, _, d, he⟩
  have take : ∀ i < h.C.sizes.length, ∃ T, h.Takes q c i T := fun i hi => by
    obtain ⟨u, U, ul⟩ := h.head (j := i) hq (by omega)
    have d := Sends.pay U hc
    obtain ⟨e, he⟩ := ended (en u) (d.mem h.toHost) (k := 0) rfl (List.mem_singleton_self _)
    have r : u.1.val % 8 = q := by omega
    rw [r] at d he
    exact ⟨e, u, by omega, U, r, _, _, d, he⟩
  have bound (u : S.Thread) : u.1.val / 24 < h.C.sizes.length := h.call_lt u.1
  obtain ⟨T, hT⟩ := take 0 pos
  obtain ⟨z, zs, last⟩ := last_step hq hT.step i0 l0
  refine ⟨z, zs, last, ?_⟩
  have K1 := tks_le (h := h) (q := q) (c := c) (s := z) (n := h.C.sizes.length) fun _ _ _ ⟨u, ui, _⟩ => ui ▸ bound u
  have K2 := tks_ge (h := h) (q := q) (c := c) (s := z) (n := h.C.sizes.length) fun i hi => let ⟨T, hT⟩ := take i hi; ⟨T, upto_last zs last hT.step, hT⟩
  have A1 := arrs_le (h := h) (q := q) (c := c) (s := z) (V := Finset.range h.C.sizes.length ×ˢ nums q c) fun _ _ _ _ hA => Finset.mem_product.2 ⟨Finset.mem_range.2 (let ⟨u, _, ui, _⟩ := hA; ui ▸ bound u), hA.mem⟩
  have A2 := arrs_ge (h := h) (q := q) (c := c) (s := z) (V := Finset.range h.C.sizes.length ×ˢ nums q c) fun i b m => by
    obtain ⟨m1, m2⟩ := Finset.mem_product.1 m
    obtain ⟨e, hA⟩ := come i (Finset.mem_range.1 m1) b m2
    exact ⟨e, upto_last zs last hA.step, hA⟩
  rw [Finset.card_product, Finset.card_range, Host.card_nums hq] at A1 A2
  rw [leaves_num hq zs, Nat.le_antisymm K1 K2, Nat.le_antisymm A1 A2]
  congr 1
  rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl <;> simp only [due] <;> simp <;> omega

end Hist
end Lachesis.AllReduceSglOneFence
