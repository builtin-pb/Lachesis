import Kernels.MegaMoe.Jobs9
import Kernels.MegaMoe.Behind

/-! # Both lanes tell one task -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

theorem join2678 : ((List.range len).all fun p => together p || !Nat.beq (joinAt p) 2678) = true ∧ together 2678 = true ∧ together 1270 = true := by decide +kernel
theorem ans_shared : shufL.all (fun s => sharedVar (ans s 0) && (line s).2.mask.isSome) = true := by decide +kernel
theorem line2692 : (∃ m, line 2692 = (none, .barWarp m)) ∧ line 2680 = (some (2066, true), .bra 2692) ∧ look (bankAt 2680) 2066 = some (.binary (.setp .gt 32 false) (.unary .mov (.var 2)) (.lit 1)) ∧ headOf 2691 = 2678 ∧ headOf 2711 = 2700 ∧ predT 2700 = [2678] := ⟨⟨_, by rfl⟩, by decide +kernel⟩

namespace World
variable {N : Nat → Nat}

/-- A warp's meetings are counted one by one. -/
theorem meet_visit {t : Thread k} {M : Nat} : ∀ {F}, F ≤ (W.runs t).length → W.Past t F → M < (W.st t F).meets → ∃ m < F, (W.st t m).meets = M ∧ (line (W.pc t m)).2.mask.isSome
  | 0, _, _, h => by
    rw [show (W.st t 0).meets = 0 from by rw [(W.tape t).start.1]; rfl] at h; cases h
  | F + 1, hF, hp, h => by
    by_cases h1 : M < (W.st t F).meets
    · obtain ⟨m, a, b⟩ := meet_visit (by omega) (hp.mono (Nat.le_succ F)) h1; exact ⟨m, by omega, b⟩
    · have hr := List.getElem?_eq_getElem (show F < (W.runs t).length by omega)
      by_cases hm : (line (W.pc t F)).2.mask.isSome
      · have := (prem W).counts hr hm trivial (hp.mono (Nat.le_succ F)) (W.clean (hp.mono (Nat.le_succ F)))
        exact ⟨F, Nat.lt_succ_self F, by omega, hm⟩
      · have := (W.nx hr).meets0 (by simpa using hm)
        omega

/-- **Mates come to one end of a round.** -/
theorem mates_won (TN : Lanes W N) {t u : Thread k} (hm : Mate t u) {J s g T J' : Nat} (h : W.Won N t J s g T) (hJ : J ≤ (W.runs t).length) (hp : W.Past t J) (hpc : W.pc t J = 2678) (hJ' : J' ≤ (W.runs u).length) (hp' : W.Past u J') (hpc' : W.pc u J' = 2678) (hc : cnt (W.st t) 1270 J = cnt (W.st u) 1270 J') : ∃ g', W.Won N u J' s g' T := by
  obtain ⟨j1, j2, j3⟩ := join2678
  have hG := h.2.1
  obtain ⟨g1, g2, g3, g4⟩ := hG
  have hs := List.all_eq_true.1 ans_shared _ h.1
  rw [Bool.and_eq_true] at hs
  have hmk : (line (W.pc t g)).2.mask.isSome := by rw [g2]; exact hs.2
  have hgl : g < (W.runs t).length := g1.trans_le hJ
  have hlt : (W.st t g).meets < (W.st u J').meets := by
    by_contra hn
    obtain ⟨j, hj, Tg⟩ := behind hm hgl hJ' (hp.mono g1.le) hp' hmk (Nat.le_of_not_lt hn)
    obtain ⟨q, q1, q2⟩ := Tg.hd
    have hq : q = 2678 := by
      rcases q2 with ⟨h, -⟩ | ⟨h, -⟩ | h
      · exact h.symm.trans hpc'
      · rw [show (W.st u J').pc = 2678 from hpc', j2] at h; cases h
      · rw [show (W.st u J').pc = 2678 from hpc'] at h; exact absurd h (by decide)
    subst hq
    have hjl := (W.way t).pc_lt (show j < _ by omega)
    have h1 : W.pc t j = 2678 := by
      rcases q1 with ⟨h, -⟩ | ⟨h, h'⟩ | h
      · exact h
      · have := List.all_eq_true.1 j1 _ (List.mem_range.2 hjl)
        rw [h, h'] at this; cases this
      · omega
    have h2 := Tg.cnt 1270 j3
    have := (W.way t).cnt_mono (K := 2678) (show j + 1 ≤ J by omega)
    have h3 := (W.way t).inside once_ends.2.2.2 (show j < J by omega) hJ (by rw [show (W.st t J).pc = 2678 from hpc]; decide) (by rw [show (W.st t j).pc = 2678 from h1]; simp) (by rw [h2, hc])
    rw [show (W.st t J).pc = 2678 from hpc] at h3; cases h3
  obtain ⟨m, m1, m2, m3⟩ := meet_visit hJ' hp' hlt
  obtain ⟨a1, a2, a3⟩ := (prem W).alike hm hgl (show m < (W.runs u).length by omega) (hp.mono g1.le) (hp'.mono m1.le) (W.clean (hp.mono g1)) (W.clean (hp'.mono m1)) hmk m3 trivial m2.symm
  have hcm := a2.cnt 1270 j3
  obtain ⟨x, hx⟩ : ∃ x, (Instr.dsts (line s).2)[0]? = some x := by
    obtain ⟨⟨K, p, s', v, b0⟩, hx, hs⟩ := shuf_draw s h.1
    change s' = s at hs; subst hs
    obtain ⟨x, q, a, e, m, l1, -⟩ := (draw_text hx).sh
    exact ⟨x, by rw [l1]; rfl⟩
  have e1 := (W.way t).gave hgl (k := 0) (r := x) (by rw [show (W.st t g).pc = s from g2]; exact hx) (by decide)
  have e2 := (W.way u).gave (show m < (W.runs u).length by omega) (k := 0) (r := x) (by rw [show (W.st u m).pc = s from a1.symm.trans g2]; exact hx) (by decide)
  rw [show (W.st t g).pc = s from g2] at e1
  rw [show (W.st u m).pc = s from a1.symm.trans g2] at e2
  have e3 := a3 0 x (by rw [g2]; exact hx) (by rw [g2]; exact hs.1)
  exact ⟨m, (win_out TN h.1 ⟨m1, a1.symm.trans g2, by rw [← hcm, g3, hc], by rw [e2, ← e3, ← e1]; exact g4⟩ h.2.2.1 hJ' hp' hpc').1⟩

theorem cut_one {b e q r e' q' r' : Nat} (h : Cut N b e q r) (h' : Cut N b e' q' r') : e = e' ∧ q = q' ∧ r = r' := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := h
  obtain ⟨b1, b2, b3, b4, b5⟩ := h'
  obtain rfl := sum_one a2 a3 b2 b3
  exact ⟨rfl, by omega, by rw [a5, b5, a4, b4]⟩

/-- Two ends by one ticket have the same words. -/
theorem same_words {t u : Thread k} (hc : t.1 = u.1) {J s g T J' g' : Nat} (h : W.Won N t J s g T) (h' : W.Won N u J' s g' T) : ∀ tm ∈ taskV, tm.eval (W.ρ t J) = tm.eval (W.ρ u J') := by
  obtain ⟨-, -, -, a1, a2, a3, a4, a5, a6, a7⟩ := h
  obtain ⟨-, -, -, b1, b2, b3, b4, b5, b6, b7⟩ := h'
  rw [a3] at a5; rw [b3] at b5
  obtain ⟨c1, c2, c3⟩ := cut_one a5 b5
  intro tm htm
  simp only [taskV, List.mem_cons, List.not_mem_nil, or_false] at htm
  rcases htm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Term.eval, a1, b1, a3, b3, a4, b4, a6, b6, a7, b7, c1, c2, c3, hc]

theorem pair_lane {c c' : Nat} {u u' : Thread k} (h1 : ld u.1 + ln u = c) (h2 : ld u'.1 + ln u' = c') (h3 : u.1.val = ld c) (h4 : u'.1.val = ld c') (h5 : wp u = 7) (h6 : wp u' = 7) (hc : ld c = ld c') : Mate u u' := ⟨Fin.ext (by omega), by omega⟩

/-- Where a lane that tells the end was. -/
theorem end_at {t : Thread k} {iu : Nat} (h1 : iu < (W.runs t).length) (h2 : W.Past t iu) (h : W.pc t iu = 2711) : ∃ a, a < iu ∧ W.pc t a = 2678 ∧ W.Past t a ∧ cnt (W.st t) 1270 a = cnt (W.st t) 1270 iu ∧ W.ρ t a 138405 ≠ 0 := by
  obtain ⟨-, -, -, l1, l2, l3⟩ := line2692
  obtain ⟨a, a1, a2, a3, a4, a5, -⟩ := arrived W h1.le h2 h (by decide) l2 (by decide) (by decide) (by decide)
  have := came_from W a2 a4 (by decide) (by decide +kernel)
  rw [l3, List.mem_singleton] at this
  obtain ⟨-, -, -, -, -, -, -, -, h9, h10⟩ := heads_loop
  exact ⟨a, by omega, this, a3.mono (Nat.le_succ a), by rw [cnt_step this (by decide), a5], (took_br a2 this h9 h10).1 (by rw [a4]; decide)⟩

/-- **Both blocks of a pair are told one task.** -/
theorem pair_post (TN : Lanes W N) {c c' n x y y' : Nat} (h : Posted W c n x y) (h' : Posted W c' n x y') (hc : ld c = ld c') : y = y' := by
  obtain ⟨u, iu, h⟩ := h
  obtain ⟨u', iu', h'⟩ := h'
  have hm := pair_lane h.2.2.1 h'.2.2.1 h.2.2.2.1 h'.2.2.2.1 h.2.2.2.2.1 h'.2.2.2.2.1 hc
  -- a lane that tells a task has no mate that tells the end
  have no : ∀ {u u' : Thread k} {iu J s g T c n x y : Nat}, Mate u u' → Told8 W c n x y u iu → W.pc u iu = 2711 → J ≤ (W.runs u').length → W.pc u' J = 2678 → W.Past u' J → cnt (W.st u') 1270 J = n + 1 → W.Won N u' J s g T → False := fun {u u' iu J s g T c n x y} hm h h1 h2 h3 h4 h5 h6 => by
    obtain ⟨a, a1, a2, a3, a4, a5⟩ := end_at h.1 h.2.1 h1
    obtain ⟨g', hW⟩ := mates_won TN ⟨hm.1.symm, hm.2.symm⟩ h6 h2 h4 h3 (a1.trans h.1).le a3 a2 (by rw [h5, a4, h.2.2.2.2.2.1])
    exact a5 hW.2.2.2.2.1
  rcases stand TN h with ⟨h1, h2⟩ | ⟨-, J, s, g, T, a1, a2, a3, a4, a5, tm, a6, a7⟩ <;> rcases stand TN h' with ⟨h1', h2'⟩ | ⟨-, J', s', g', T', b1, b2, b3, b4, b5, tm', b6, b7⟩
  · rw [h2, h2']
  · exact (no hm h h1 (b1.trans h'.1.le) b2 b3 b4 b5).elim
  · exact (no ⟨hm.1.symm, hm.2.symm⟩ h' h1' (a1.trans h.1.le) a2 a3 a4 a5).elim
  · rw [a6] at b6; cases b6
    obtain ⟨g2, hW⟩ := mates_won TN hm a5 (a1.trans h.1.le) a3 a2 (b1.trans h'.1.le) b3 b2 (by rw [a4, b4])
    have := same_words hm.1 a5 hW tm (List.mem_of_getElem? a6)
    rw [a7, b7, this]

theorem told_words (TN : Lanes W N) {c n kd0 e q b r : Nat} (h0 : Posted W c n 0 kd0) (hk : kd0 ≠ 0) (h1 : Posted W c n 1 e) (h2 : Posted W c n 2 q) (h4 : Posted W c n 4 b) (h5 : Posted W c n 5 r) : Cut N b e q r ∧ q < blk (N e) := by
  obtain ⟨u, iu, J, s, g, T, -, -, -, -, -, -, hW, -, hw⟩ := job_won TN h0 hk
  have hB := sum_blk TN.small
  obtain ⟨l1, -⟩ := won_low TN hW
  obtain ⟨-, -, -, -, -, a3, -, a5, -, -⟩ := hW
  have e1 := hw h1 rfl; have e2 := hw h2 rfl; have e4 := hw h4 rfl; have e5 := hw h5 rfl
  simp only [Term.eval] at e1 e2 e4 e5
  obtain ⟨c1, c2, c3, c4, c5⟩ := a5
  have hstep : sumTo N (W.ρ u J 138407 + 1) = sumTo N (W.ρ u J 138407) + blk (N (W.ρ u J 138407)) := by simp [sumTo, nOf, c1]
  have hpos : 0 < N (W.ρ u J 138407) := by
    by_contra h0; rw [show N (W.ρ u J 138407) = 0 by omega, show blk 0 = 0 by decide] at hstep; omega
  obtain ⟨-, d2, -⟩ := step239 (q := W.ρ u J 138408) hpos (TN.each _ c1) (by omega)
  rw [Nat.mod_eq_of_lt (by omega)] at e1 e2 e4 e5
  subst e1 e2 e4 e5
  exact ⟨⟨c1, c2, c3, c4, c5⟩, by omega⟩

theorem slice_one {w q r q' r' : Nat} (hw : w = 4 ∨ w = 8) (h1 : r < w) (h2 : r' < w) (h : w * (q % 2) + r = w * (q' % 2) + r') : q % 2 = q' % 2 ∧ r = r' := by
  rcases hw with rfl | rfl <;> omega

/-- **No task is given twice.** -/
theorem once_job (TN : Lanes W N) {c c' n n' kd0 b s : Nat} (h : Job W c n kd0 b s) (h' : Job W c' n' kd0 b s) (hk : kd0 ≠ 0) : ld c = ld c' ∧ n = n' := by
  obtain ⟨K, p, s1, v, b0, w, i, e, x, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := job_tix TN h hk
  obtain ⟨K', p', s2, v', b0', w', i', e', x', b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := job_tix TN h' hk
  have hk' : (s1 ≤ 1310 ↔ s2 ≤ 1310) := by
    rw [a7] at b7; unfold kd at b7
    by_cases h1 : s1 ≤ 1310 <;> by_cases h2 : s2 ≤ 1310 <;> simp [h1, h2] at b7 ⊢
  have hwd : wd s1 = wd s2 := by unfold wd; simp only [hk']
  have hw48 : wd s2 = 4 ∨ wd s2 = 8 := by unfold wd; split <;> simp
  rw [a9, slice, slice, hwd] at b9
  rw [a8, hwd] at b8
  have hpos : 0 < wd s2 := by omega
  obtain ⟨c1, c2⟩ := slice_one hw48 (Nat.mod_lt _ hpos) (Nat.mod_lt _ hpos) b9
  have c3 : x % 2 ^ 32 = x' % 2 ^ 32 := by rw [← Nat.div_add_mod (x % 2 ^ 32) (wd s2), ← Nat.div_add_mod (x' % 2 ^ 32) (wd s2), b8, c2]
  have d1 : ctr w.1 p = (if s1 ≤ 1310 then 28 else 36) + 4 * ((w.1.val / 2 + oth s1) % 2) := (draw_flat _ a1).2.2.2 _ (W.set.cta w)
  have d2 : ctr w'.1 p' = (if s2 ≤ 1310 then 28 else 36) + 4 * ((w'.1.val / 2 + oth s2) % 2) := (draw_flat _ b1).2.2.2 _ (W.set.cta w')
  obtain ⟨f1, f2, -⟩ := tix_once TN a2 b2 (by rw [d1, d2, a3, b3, c1]; simp only [hk']) c3
  subst f1 f2
  exact ⟨by rw [← a3, b3], by omega⟩
/-- The blocks of the experts before one, as the scheduler sums them up. -/
theorem blocks_sum (k : KLaunch) (C : Call) {e : Nat} (h : e ≤ 16) : blocksTo k C e = sumTo (rowsOf C (rows k)) e := by
  induction e with
  | zero => rfl
  | succ e ih =>
    unfold blocksTo at ih ⊢
    rw [List.range_succ, List.map_append, List.sum_append, ih (by omega)]
    simp [sumTo, nOf, show e < 16 by omega]
theorem blocks_all (k : KLaunch) (C : Call) : sumTo (rowsOf C (rows k)) 32 = blocksTo k C 16 := by
  rw [blocks_sum k C le_rfl]
  have h0 : ∀ m, 16 ≤ m → sumTo (rowsOf C (rows k)) m = sumTo (rowsOf C (rows k)) 16 := fun m hm => by
    induction m with
    | zero => omega
    | succ m ih =>
      rcases Nat.lt_or_eq_of_le hm with h | h
      · rw [sumTo, ih (by omega)]; simp only [nOf, show ¬m < 16 by omega, ite_false]; rfl
      · rw [← h]
  exact h0 32 (by decide)
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.pair_post
#print axioms Lachesis.MegaMoe.World.once_job
