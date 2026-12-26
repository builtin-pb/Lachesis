import Kernels.MegaMoeEightGpus.Jobs7

/-!
# No counter comes round

Of each pair of blocks the lane that has met most often speaks. What the 74 have heard are draws, each of another; and nearly all draws have been heard. A lane draws in vain but a few times, so all in all fewer than 2 ^ 32 draws are made. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Arith Look Finset

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-- **No counter comes round**, as `small`, where some draws are not heard yet and a turn is begun. -/
theorem small_ {B : Nat} (hB : B ≤ 559) {two : Bool} {T : Fin 74 → List Arith.Draw} (spent : ∀ s, ∀ q < 2, from_ two q (T s) ≤ sides two (Arith.lim B two) (T s) + 9) {N : Nat → Nat}
    (once : ∀ q < 2, ∀ c, ∑ s, (T s).count (two, q, c) ≤ ((range (N q)).filter fun n => n % 2 ^ 32 = c).card)
    (all : ∀ q < 2, N q ≤ ∑ s, (from_ two q (T s) + 1)) : ∀ q < 2, N q < 2 ^ 32 := by
  have h1 : ∀ q < 2, N q ≤ ∑ s, sides two (Arith.lim B two) (T s) + 740 := fun q hq => by
    refine (all q hq).trans ((sum_le_sum fun s _ => Nat.add_le_add_right (spent s q hq) 1).trans ?_)
    simp only [add_assoc]; rw [sum_add_distrib]; simp
  have h2 : ∀ q < 2, ∑ s, got (Arith.part two q (Arith.lim B two)) (T s) ≤ Arith.lim B two * (N q / 2 ^ 32 + 1) := fun q hq => by
    simp only [got_sum]
    rw [sum_comm, Arith.part, sum_product, sum_singleton, sum_product, sum_singleton]
    have h0 : ∑ _c ∈ range (Arith.lim B two), (N q / 2 ^ 32 + 1) = Arith.lim B two * (N q / 2 ^ 32 + 1) := by rw [sum_const, card_range, smul_eq_mul]
    rw [← h0]
    refine sum_le_sum fun c _ => (once q hq c).trans ?_
    by_cases hc : c < 2 ^ 32
    · rw [← Nat.count_eq_card_filter_range]
      refine (Nat.count_mono_left fun n _ h => ?_).trans ((Nat.count_modEq_card (r := 2 ^ 32) (N q) (by decide) c).le.trans (by split_ifs <;> omega))
      exact h.trans (Nat.mod_eq_of_lt hc).symm
    · rw [filter_false_of_mem fun n _ h => hc (by rw [← h]; exact Nat.mod_lt n (by decide)), card_empty]; exact Nat.zero_le _
  have h3 : Arith.lim B two ≤ 7826 := by unfold Arith.lim; split <;> omega
  simp only [sides, sum_add_distrib] at h1
  have h4 := (h2 0 (by decide)).trans (Nat.mul_le_mul_right _ h3)
  have h5 := (h2 1 (by decide)).trans (Nat.mul_le_mul_right _ h3)
  have h6 := h1 0 (by decide)
  have h7 := h1 1 (by decide)
  intro q hq
  interval_cases q <;> omega

namespace World
open Classical in
/-- How far a thread has done all it began. -/
noncomputable def upTo (W : World k C) (t : Thread k) : Nat := Nat.findGreatest (W.Past t) (W.runs t).length
open Classical in
theorem upTo_le (t : Thread k) : W.upTo t ≤ (W.runs t).length := Nat.findGreatest_le _
open Classical in
theorem upTo_past (t : Thread k) : W.Past t (W.upTo t) := by
  exact Nat.findGreatest_spec (P := W.Past t) (m := 0) (Nat.zero_le _) fun _ h => absurd h (Nat.not_lt_zero _)
open Classical in
theorem le_upTo {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) : i ≤ W.upTo t := by
  exact Nat.le_findGreatest hi hp

/-- Lanes that speak for the pairs: of each scheduler's warp the one that has met most often. -/
def Speak (W : World k C) (z : Fin 74 → Thread k) : Prop := ∀ s, (z s).1.val = 2 * s.val ∧ wp (z s) = 7 ∧ ∀ u, Mate u (z s) → (W.st u (W.upTo u)).meets ≤ (W.st (z s) (W.upTo (z s))).meets
theorem speakers (W : World k C) : ∃ z : Fin 74 → Thread k, W.Speak z := by
  classical
  have : ∀ s : Fin 74, ∃ z : Thread k, z.1.val = 2 * s.val ∧ wp z = 7 ∧ ∀ u, Mate u z → (W.st u (W.upTo u)).meets ≤ (W.st z (W.upTo z)).meets := fun s => by
    have h1 := W.set.nctas; have h2 := W.set.nthreads
    let t0 : Thread k := (⟨2 * s.val, by omega⟩, ⟨224, by omega⟩)
    obtain ⟨z, hz, hm⟩ := exists_max_image (univ.filter fun u : Thread k => u.1.val = 2 * s.val ∧ wp u = 7) (fun u => (W.st u (W.upTo u)).meets) ⟨t0, mem_filter.2 ⟨mem_univ _, rfl, (by decide : 224 / 32 = 7)⟩⟩
    obtain ⟨-, z1, z2⟩ := mem_filter.1 hz
    exact ⟨z, z1, z2, fun u hu => hm u (mem_filter.2 ⟨mem_univ _, by rw [hu.1]; exact z1, hu.2.trans z2⟩)⟩
  choose z hz using this
  exact ⟨z, hz⟩

/-- How many of the tickets heard are such, by the records that heard them. -/
theorem count_tickets (P : Arith.Draw → Prop) [DecidablePred P] (t : Thread k) (m : Nat) : ∀ F, (W.tickets t m F).countP (fun x => P x) = ((range F).filter fun i => ∃ y ∈ W.heardT t m i, P y).card
  | 0 => rfl
  | F + 1 => by
    rw [tickets, List.countP_append, count_tickets P t m F, range_add_one, filter_insert]
    have h1 : W.heardT t m F = [] ∨ ∃ y, W.heardT t m F = [y] := by
      unfold heardT; split
      · rename_i m' two q _; cases Nat.beq m' m <;> simp
      · exact .inl rfl
    rcases h1 with h | ⟨y, h⟩
    · rw [h, ite_eq_right (by simp)]; rfl
    · rw [h]
      by_cases hP : P y
      · rw [ite_eq_left ⟨y, by simp, hP⟩, card_insert_of_notMem (by simp)]; simp [hP]
      · rw [ite_eq_right (by simpa using hP)]; simp [hP]

/-- What is heard at a record is a draw's number. -/
theorem heard_is {t : Thread k} {m i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) {y : Arith.Draw} (h : y ∈ W.heardT t m i) : ∃ d ∈ pulls, W.pc t i = d.p + 1 ∧ d.m = m ∧ y = (d.two, d.side (home t), W.ρ t (i + 1) (ans (d.p + 1) 0) % 2 ^ 32) := by
  unfold heardT at h; split at h
  · rename_i m' two q hx
    have hs := hears_in hx
    obtain ⟨d, hd, e⟩ := pulls_all _ hs (fun h => dead hi.le hp (by rw [h]; decide)) (fun h => dead hi.le hp (by rw [h]; decide))
    rw [← e, pulls_hear d hd] at hx
    simp only [Option.some.injEq, Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl, rfl⟩ := hx
    refine ⟨d, hd, e.symm, ?_⟩
    by_cases hm : d.m = m
    · rw [hm] at h; rw [← e] at h; simpa [hm] using h
    · rw [show Nat.beq d.m m = false from by rw [beq_dec]; exact decide_eq_false hm] at h; cases h
  · cases h
theorem heard_at {t : Thread k} {i : Nat} {d : Pull_} (hd : d ∈ pulls) (hpc : W.pc t i = d.p + 1) : W.heardT t d.m i = [(d.two, d.side (home t), W.ρ t (i + 1) (ans (d.p + 1) 0) % 2 ^ 32)] := by
  unfold heardT; rw [hpc, pulls_hear d hd]; simp

theorem rank_lt {m : Nat} {two : Bool} {q : Nat} {e : W.E} (h : e ∈ W.drawsOf m two q) : W.rank_ m two q e < (W.drawsOf m two q).card := by
  classical
  unfold rank_
  refine card_lt_card ⟨filter_subset .., fun h1 => ?_⟩
  exact W.ha.wf.co_irrefl e (mem_filter.1 (h1 h)).2
theorem rank_inj (U : W.X.Each Uses) (O : Opened W) {m : Nat} {two : Bool} {q : Nat} (hm : m < 3) (hq : q < 2) (hx : ∃ d ∈ pulls, d.m = m ∧ d.two = two) {e f : W.E} (h : e ∈ W.drawsOf m two q) (h' : f ∈ W.drawsOf m two q) (hr : W.rank_ m two q e = W.rank_ m two q f) : e = f := by
  classical
  by_contra hne
  have hc := ctr_counted U O.begins hm hq hx
  have hin : buf k (ctrOf m two q + 0) ∈ wordAt k.r (ctrOf m two q) 4 := mem_word.2 ⟨0, by decide, rfl⟩
  have over : ∀ {e f : W.E}, e ∈ W.drawsOf m two q → f ∈ W.drawsOf m two q → W.H.Overlap e f := fun h h' => ⟨_, by rw [Exec.In, (draw_facts h).2.2.2]; exact hin, by rw [Exec.In, (draw_facts h').2.2.2]; exact hin⟩
  have key : ∀ {e f : W.E}, e ∈ W.drawsOf m two q → f ∈ W.drawsOf m two q → W.H.co e f → W.rank_ m two q e < W.rank_ m two q f := fun {e f} h h' hco => by
    unfold rank_
    refine card_lt_card ⟨fun x hx => ?_, fun h1 => ?_⟩
    · obtain ⟨x1, x2⟩ := mem_filter.1 hx
      exact mem_filter.2 ⟨x1, W.ha.wf.co_trans _ _ _ x2 hco (over x1 h')⟩
    · exact W.ha.wf.co_irrefl e (mem_filter.1 (h1 (mem_filter.2 ⟨h, hco⟩))).2
  obtain ⟨-, -, a1, a2⟩ := draw_facts h
  obtain ⟨-, -, b1, b2⟩ := draw_facts h'
  rcases W.ha.wf.co_total e f a1 b1 (over h h') hne with h1 | h1
  · have := key h h' h1; omega
  · have := key h' h h1; omega
end World
end Lachesis.MegaMoeEightGpus
