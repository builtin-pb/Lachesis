import Kernels.MegaMoeEightGpus.Told8

/-! # The last block to tell an expert's count knows how many the rank sends -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Finset

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

namespace World
/-- The rank sends an expert at most 12,288 rows and places. -/
theorem sent_low (W : World k C) {d e : Nat} : C.sent k.j k.r d e ≤ 12288 := by
  refine (card_filter_le _ _).trans ?_
  rw [card_product, card_range, card_range, W.set.rows, Option.getD_some]
  have := W.set.rows_le; omega

section
variable (U : W.X.Each Uses) (B : Begins W) (Kn : Experts W)
include U B Kn

/-- **What a block read before its own add of expert `e`'s count**: those `F` that others told before it, and how many blocks these are. -/
theorem told_base {e n : Nat} {a : W.E} (ha : Tells W e a) (hn : W.H.rv a = .num n) :
    ∃ F : Finset W.E, (∀ b, b ∈ F ↔ Tells W e b ∧ W.H.co b a) ∧ n % 2 ^ 32 = ∑ b ∈ F, (cell k C (W.H.ctaOf b).2 e).card ∧ n / 2 ^ 32 = F.card ∧ F.card < (tellers W e).card ∧ n % 2 ^ 32 + (cell k C (W.H.ctaOf a).2 e).card ≤ (items k C e).card ∧
      (F.card = 147 → n % 2 ^ 32 + (cell k C (W.H.ctaOf a).2 e).card = (items k C e).card ∧ ∀ b, Tells W e b → b = a ∨ W.H.co b a) := by
  classical
  have hA := mem_tellers.2 ha
  have hb := (tell_tally U B Kn ha.lt).before W.ha a hA
  rw [hn, word_length, Nat.zero_add] at hb
  have hb := Val.num.inj hb
  have hinj : Set.InjOn (fun b => (W.H.ctaOf b).2) (tellers W e : Set W.E) := fun x hx y hy h => tells_inj Kn (mem_tellers.1 (mem_coe.1 hx)) (mem_tellers.1 (mem_coe.1 hy)) h
  have hsub : ∀ {G : Finset W.E}, G ⊆ tellers W e → G.image (fun b => (W.H.ctaOf b).2) ⊆ range 148 := fun hG c hc => by
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hc
    exact mem_range.2 (mem_tellers.1 (hG hx)).facts.2.2.2.2.1
  obtain ⟨F, hF⟩ : ∃ F, F = (tellers W e).filter (W.H.co · a) := ⟨_, rfl⟩
  have hFs : F ⊆ tellers W e := hF ▸ filter_subset _ _
  have hFa : a ∉ F := fun h => by rw [hF] at h; exact W.ha.wf.co_irrefl a (mem_filter.1 h).2
  have hins : insert a F ⊆ tellers W e := insert_subset hA hFs
  have hc1 := card_le_card (hsub hins)
  rw [card_image_of_injOn (hinj.mono (coe_subset.2 hins)), card_insert_of_notMem hFa, card_range] at hc1
  have hc2 := card_le_card hins
  rw [card_insert_of_notMem hFa] at hc2
  have hsum : ∑ b ∈ F, tellAdd W e b = ∑ b ∈ F, (cell k C (W.H.ctaOf b).2 e).card + F.card * 4294967296 := by
    unfold tellAdd; rw [sum_add_distrib, sum_const, smul_eq_mul]
  have hS : ∑ b ∈ F, (cell k C (W.H.ctaOf b).2 e).card ≤ F.card * 120 := by
    have := sum_le_card_nsmul F (fun b => (cell k C (W.H.ctaOf b).2 e).card) 120 fun _ _ => cell_card
    simpa using this
  have hb : n = (∑ b ∈ F, tellAdd W e b) % 2 ^ (8 * 8) := by rw [hF]; convert hb
  rw [hsum] at hb
  have hlow : n % 2 ^ 32 = ∑ b ∈ F, (cell k C (W.H.ctaOf b).2 e).card ∧ n / 2 ^ 32 = F.card := by
    generalize ∑ b ∈ F, (cell k C (W.H.ctaOf b).2 e).card = S at hb hS ⊢
    omega
  have hall : ∑ b ∈ insert a F, (cell k C (W.H.ctaOf b).2 e).card = n % 2 ^ 32 + (cell k C (W.H.ctaOf a).2 e).card := by rw [sum_insert hFa, hlow.1, Nat.add_comm]
  have himg : ∑ b ∈ insert a F, (cell k C (W.H.ctaOf b).2 e).card = ∑ c ∈ (insert a F).image (fun b => (W.H.ctaOf b).2), (cell k C c e).card := (sum_image (f := fun c => (cell k C c e).card) (hinj.mono (coe_subset.2 hins))).symm
  refine ⟨F, fun b => by rw [hF, mem_filter, mem_tellers], hlow.1, hlow.2, by omega, ?_, fun h147 => ⟨?_, fun b hb => ?_⟩⟩
  · rw [← hall, himg, ← items_blocks W.set]
    exact sum_le_sum_of_subset (hsub hins)
  · rw [← hall, himg, ← items_blocks W.set, eq_of_subset_of_card_le (hsub hins) (by rw [card_image_of_injOn (hinj.mono (coe_subset.2 hins)), card_insert_of_notMem hFa, card_range]; omega)]
  · have h148 : (tellers W e).card ≤ 148 := by
      have := card_le_card (hsub (subset_refl (tellers W e)))
      rwa [card_image_of_injOn hinj, card_range] at this
    have hb := mem_tellers.2 hb
    rw [← eq_of_subset_of_card_le hins (by rw [card_insert_of_notMem hFa]; omega)] at hb
    rcases mem_insert.1 hb with h | h
    · exact .inl h
    · rw [hF] at h; exact .inr (mem_filter.1 h).2

/-- The number that a lane has read of the rank's word, further on in its round. -/
theorem read_held {x : Turn3} (hx : x ∈ turns3) {t : Thread k} {i p : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : W.pc t i = p) (hh : headOf p = x.head) (hl : x.ad < p) :
    ∃ a n, Tells W (x.of t) a ∧ (W.H.ctaOf a).2 = t.1.val ∧ W.H.rv a = .num n ∧ n < 2 ^ 64 ∧ W.ρ t i (ans x.ad 0) = n ∧ W.H.ev a = .own t (t, i - (p - x.ad)) 0 (.acc ⟨bytesOf k k.r (768 + 8 * x.of t) 8, .rmw (.strong (.relaxed, .relaxed) .gpu) (.atom (.alu (.add 64)) [(cell k C t.1 (x.of t)).card + 4294967296] 8) (some .ret) (.num n)⟩) := by
  obtain ⟨-, -, -, -, -, -, hd1, -, hd2, -⟩ := turn_heads x hx
  obtain ⟨m1, m2, m3, m4⟩ := ans_seen W hi h (q := x.ad) (by omega) hl
  obtain ⟨u, pk, h3, h4⟩ := at_tell Kn hx m1 (hp.mono m2.le) m3
  obtain ⟨a, ha⟩ := there m1 (hp _ m2) h3
  have hT := tells_at Kn hx ha m3
  obtain ⟨n, hn⟩ : ∃ n, W.H.rv a = .num n := ⟨_, (tell_tally U B Kn hT.lt).before W.ha a (mem_tellers.2 hT)⟩
  have hlt64 := W.ha.rv_num_lt hT.facts.2.1 hn
  rw [hT.facts.2.2.2.1, width_sum (exw_bits W), word_length] at hlt64
  have hu : u = .num n := by simpa [Exec.rv, Exec.acc?, ha, Op.rv?, Op.mapR] using hn
  subst hu
  refine ⟨a, n, hT, by rw [cta_own ha], hn, hlt64, ?_, ha⟩
  rw [m4 0 (by decide), (turn_lines1 x hx).2.1]
  change ((W.st t _).regs x.ra).getD 0 = _
  rw [h4, Option.getD_some]; exact Nat.mod_eq_of_lt hlt64

/-- **A lane past the test (336, 372, 409) is of the last block to tell**, and has how many rows and places the rank sends its expert. -/
theorem total_held {x : Turn3} (hx : x ∈ turns3) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = x.pu ∨ W.pc t i = x.re) :
    (W.ρ t i (ans x.ad 0) + W.ρ t i (ans x.ld 0)) % 2 ^ 32 = C.sent k.j k.r (x.of t / 48) (x.of t % 48) ∧ ∃ a, Tells W (x.of t) a ∧ (W.H.ctaOf a).2 = t.1.val ∧ ∀ b, Tells W (x.of t) b → b = a ∨ W.H.co b a := by
  obtain ⟨q1, q2, q3, q4, -, -, q5, -, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, -⟩ := turn_heads x hx
  obtain ⟨p, hp', h, hh, hl, hb⟩ : ∃ p, p < 437 ∧ W.pc t i = p ∧ headOf p = x.head ∧ x.ad < p ∧ x.br < p := by
    rcases hpc with h | h
    · exact ⟨_, by omega, h, q3, by omega, by omega⟩
    · exact ⟨_, by omega, h, q2, by omega, by omega⟩
  obtain ⟨a, n, hT, hca, hn, hlt64, hv, -⟩ := read_held U B Kn hx hi hp h hh hl
  have hc := (W.way t).passed1 (i := i) (p := p) (q := x.br) (r := x.rb) (u := x.tg) hi.le h (by unfold len; omega) (by omega) hb (turn_lines2 x hx).1 (turn_terms x hx).2.2.2.1 (by
    have := turn_free x hx p (by rcases hpc with h' | h' <;> rw [h] at h' <;> simp [h'])
    exact this)
  simp only [Term.eval, op_ne, op_and, hv] at hc
  have h147 := high_half (by by_contra h; rw [ite_eq_left h] at hc; cases hc) hlt64
  obtain ⟨F, -, -, g2, -, -, g3⟩ := told_base U B Kn hT hn
  obtain ⟨g4, g5⟩ := g3 (by omega)
  rw [hca, items_sent W.set] at g4
  refine ⟨?_, a, hT, hca, g5⟩
  have hs := sent_low W (d := x.of t / 48) (e := x.of t % 48)
  rw [hv, count_held Kn hx hi hp h hh (by omega)]; omega
end
end World
end Lachesis.MegaMoeEightGpus
