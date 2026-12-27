import Kernels.GatedDelta.TruthAcquire

/-! # The loader's maps: seeds first, then in every lap the length of its task -/

namespace Lachesis.GatedDelta
open Front Flow Warp

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded}

namespace History
variable {H : History k d} {t L : Thread k} {n i j m b : Nat} {r : Rec} {q : Fin 4}

theorem lines9 {p : Nat} {q : Fin 4} (hq : q ≠ 3) (h : lineMap p = q) : (p ∈ seedLines → 5313 ≤ p ∧ p ≤ 5356) ∧ (p ∈ editLines → 5420 ≤ p ∧ p ≤ 5475) := by
  have key : seedLines.all (fun p => lineMap p == 3 || Nat.ble 5313 p && Nat.ble p 5356) = true ∧ editLines.all (fun p => lineMap p == 3 || Nat.ble 5420 p && Nat.ble p 5475) = true := by decide +kernel
  subst h
  constructor <;> intro hp
  · have := List.all_eq_true.1 key.1 p hp
    simpa [hq] using this
  · have := List.all_eq_true.1 key.2 p hp
    simpa [hq] using this

/-- An election's lines are done by the elected lane one by one. -/
theorem in_turn (hn : n ≤ (H.runs t).length) {s p e : Nat} (h0 : (H.st t (s + 1)).pc = p) (hs : s < i) (hi : i ≤ n) (hq : (H.st t i).pc = e) (he : e < Site.length) (off : List Nat)
    (ok : (List.range (e - p)).all (fun m => off.contains (p + m) || plain (line (p + m)).2) = true)
    (falls_ : ∀ x ∈ off, p ≤ x → x < e → ∃ c g, line x = (some (c, true), .bra g) ∧ ∀ j ≤ n, (H.st t j).pc = x → (H.st t j).regs c = some 0) : ∀ m, p + m ≤ e → s + 1 + m ≤ i ∧ (H.st t (s + 1 + m)).pc = p + m := by
  have T := H.st_tape t
  refine walk (H := H) (t := t) h0 hs hq fun j h8 h9 h10 h11 => ?_
  have hr := List.getElem?_eq_getElem (l := H.runs t) (i := j) (by omega)
  have hl : (H.st t (j + 1)).pc < Site.length := by
    rcases (show j + 1 ≤ i by omega).lt_or_eq with h | h
    · exact T.lt H.setup (List.getElem?_eq_getElem (l := H.runs t) (i := j + 1) (by omega))
    · rw [h, hq]; exact he
  by_cases h12 : (H.st t j).pc ∈ off
  · obtain ⟨c, g, a1, a2⟩ := falls_ _ h12 h10 h11
    exact falls hr rfl a1 (a2 j (by omega) rfl)
  · refine T.on' H.setup hr ?_ hl
    have := List.all_eq_true.1 ok ((H.st t j).pc - p) (List.mem_range.2 (by omega))
    rw [show p + ((H.st t j).pc - p) = (H.st t j).pc by omega, Bool.or_eq_true, List.contains_iff_mem] at this
    exact this.resolve_left h12

/-- The loader's elections. -/
theorem known_leds (hn : n ≤ (H.runs t).length) (well : H.Well t n) (hL : leads k t) : ∀ x ∈ [5312, 5328, 5344, 5413, 5419, 5438, 5457, 6507], ∃ c g, line x = (some (c, true), .bra g) ∧ ∀ j ≤ n, (H.st t j).pc = x → (H.st t j).regs c = some 0 := by
  have one : ∀ (p : Nat) {x q q' g : Nat} {m : Src Nat} (_ : line p = (none, .elect x q m)) (_ : line (p + 1) = (none, .alu (.not 1) q' [.reg q])) (_ : defsOf q = [p]) (_ : defsOf q' = [p + 1])
      (_ : (Nat.blt q regs && !inS (spanOf q) 0 && Nat.blt q' regs && !inS (spanOf q') 0 && Nat.blt (p + 2) Site.length && inS (spanOf q) (p + 1)) = true) (_ : line (p + 2) = (some (q', true), .bra g)) (_ : inS (spanOf q') (p + 2) = true),
      ∃ c g, line (p + 2) = (some (c, true), .bra g) ∧ ∀ j ≤ n, (H.st t j).pc = p + 2 → (H.st t j).regs c = some 0 := fun p {x q q' g m} h1 h2 h3 h4 h5 h6 h7 =>
    ⟨q', g, h6, fun j hj hp => known_led hn well hL p h1 h2 h3 h4 h5 j hj (by rw [hp]; simp only [Bool.and_eq_true, Nat.blt_eq] at h5; exact h5.1.2) _ (List.mem_singleton.2 rfl) (by rw [hp]; exact h7)⟩
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact one 5310 rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel)
  · exact one 5326 rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel)
  · exact one 5342 rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel)
  · exact one 5411 rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel)
  · exact one 5417 rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel)
  · exact one 5436 rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel)
  · exact one 5455 rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel)
  · exact one 6505 rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel)

theorem seeds9 : seedLines.all (fun p => lineMap p == 3 || (Nat.ble 5310 p && Nat.blt p 5358)) = true := by decide +kernel

/-- **The loader seeds its maps before it works.** -/
theorem load_seeded (hL : leads k t) (hi : i ≤ (H.runs t).length) (past : H.Past t i) (well : H.Well t i) (hlt : (H.st t i).pc < Site.length) (hp : inS [(5359, 6423)] (H.st t i).pc = true) (hq : q ≠ 3) :
    ∀ e < 16, ∃ j < i, H.Seeds t q j ∧ seedOff (H.st t j).pc ≤ e ∧ e < seedOff (H.st t j).pc + 4 := by
  have T := H.st_tape t
  obtain ⟨s2, h3, h4, -⟩ := since (H := H) (t := t) (I := [(5359, 6423)]) (X := [(5358, 5359), (5309, 5359)]) (by decide +kernel) (by decide) hi hlt hp
  have hr2 := List.getElem?_eq_getElem (l := H.runs t) (i := s2) (by omega)
  have hl2 := T.lt H.setup hr2
  have h4 : (H.st t s2).pc = 5358 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h4
    rcases h4 with h4 | h4
    · exact h4.1
    · exfalso
      have hc : (H.st t s2).regs 103 = some t.1.val := by
        have := ((load_laps hi past) s2 h3.le hl2).1 (by rw [h4.1]; rfl)
        rw [this, turns_none fun j hj => ?_]; · simp [task]
        by_contra hc
        have := left (H := H) (t := t) (I := [(0, 5358)]) (by decide +kernel) (i := j) (j := s2) (by
          simp only [Tree.published, Bool.not_eq_false, Bool.or_eq_true, beq_iff_eq] at hc
          rcases hc with h | h <;> rw [h] <;> rfl) hj.le (by omega) hl2
        rw [h4.1] at this; cases this
      have big := (tasks_total H.setup).2
      have hg := guard_val hi (known_tiles hi past) (p := 5307) (br := 5309) (g := 6398) (tk := 103) (L := 6397) rfl (by decide +kernel) (fun _ => rfl) (by decide +kernel) h3.le h4.1 hc
      have nc := H.setup.nctas
      have hlt := t.1.isLt
      rw [a_les, signed_nat (by omega), signed_nat (by omega), ind_zero (by omega)] at hg
      have := falls hr2 h4.1 rfl hg
      rw [h4.2, h4.1] at this; cases this
  obtain ⟨s3, h5, h6, -⟩ := since (H := H) (t := t) (I := [(5310, 5358)]) (X := [(5309, 5310)]) (by decide +kernel) (by decide) (i := s2) (by omega) hl2 (by rw [h4]; rfl)
  simp only [List.mem_singleton, Prod.mk.injEq] at h6
  have w := in_turn (H := H) (t := t) hi h6.2 h5 h3.le h4 (by decide) [5312, 5328, 5344] (by decide +kernel) fun x hx _ _ => known_leds hi well hL x (by simp at hx ⊢; omega)
  intro e he
  have h3' := List.all_eq_true.1 (List.all_eq_true.1 seeds_all q (List.mem_finRange _)) e (List.mem_range.2 he)
  obtain ⟨p, h7, h8⟩ := List.any_eq_true.1 h3'
  simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq, Nat.blt_eq] at h8
  have h9 := List.all_eq_true.1 seeds9 p h7
  simp only [h8.1.1, Bool.or_eq_true, beq_iff_eq, hq, false_or, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h9
  obtain ⟨g1, g2⟩ := w (p - 5310) (by omega)
  rw [show 5310 + (p - 5310) = p by omega] at g2
  exact ⟨s3 + 1 + (p - 5310), by omega, ⟨by rw [g2]; exact h7, by rw [g2]; exact h8.1.1, by omega⟩, by rw [g2]; omega, by rw [g2]; omega⟩

theorem load_order (hq : q ≠ 3) (hs : H.Seeds t q i) (he : H.Edits t q j) : i < j := by
  by_contra h
  have h1 := (lines9 hq hs.2.1).1 hs.1
  have h2 := (lines9 hq he.2.1).2 he.1
  have := left (H := H) (t := t) (I := [(0, 5358)]) (by decide +kernel) (i := j) (j := i) (by
    rw [← Bool.not_eq_true, inS_iff]; simp; omega) (by omega) hs.2.2.le ((H.st_tape t).lt H.setup (List.getElem?_eq_getElem hs.2.2))
  rw [← Bool.not_eq_true, inS_iff] at this; simp at this; omega

/-- The length that an edit puts in a map of the loader. -/
theorem load_dim (hn : n ≤ (H.runs t).length) (past : H.Past t n) (hi : i < n) (hq : q ≠ 3) (he : H.Edits t q i) (hd : isDim (H.st t i).pc = true) :
    ∃ v, (H.st t i).regs 103 = some v ∧ v < B k * 32 ∧ H.num t i (dimReg (H.st t i).pc) = start k (v / 32 + 1) := by
  have h := (lines9 hq he.2.1).2 he.1
  obtain ⟨v, a, b, -, c⟩ := load_rows hn past hi.le ((H.st_tape t).lt H.setup (List.getElem?_eq_getElem he.2.2)) (by rw [inS_iff]; simp; omega)
  refine ⟨v, a, b, ?_⟩
  rw [show dimReg (H.st t i).pc = 6487 by unfold dimReg; rw [ite_eq_left (by omega)]]
  simp only [num, c, Option.getD_some]

theorem start_pos (s : Setup k d) {b : Nat} (hb : b < B k) : 0 < start k (b + 1) ∧ start k (b + 1) ≤ T k := by
  have := s.host.rising b hb
  exact ⟨by omega, s.start_le hb⟩

theorem load_dims (hn : n ≤ (H.runs t).length) (past : H.Past t n) (hq : q ≠ 3) : ∀ i < n, H.Edits t q i → isDim (H.st t i).pc = true → 0 < H.num t i (dimReg (H.st t i).pc) ∧ H.num t i (dimReg (H.st t i).pc) ≤ T k := by
  intro i hi he hd
  obtain ⟨v, -, b, c⟩ := load_dim hn past hi hq he hd
  rw [c]; exact start_pos H.setup (by omega)

end History
end Lachesis.GatedDelta
