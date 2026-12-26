import Kernels.MegaMoe.LackR1
import Kernels.MegaMoe.LackS2
import Kernels.MegaMoe.Others

/-! # How far the epilogue's warps are

A warp of the epilogue that no lane of holds up in a round has come to the round's end; and a lane of it has made the round's mark. -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat}

theorem round_text : predT 2910 = [2909, 4923, 5394] ∧ (cutOf 2910).isSome ∧ headOf 2918 = 2910 ∧ headOf 4923 = 4922 ∧ domOk 4924 [(4925, 5395)] = true ∧ predT 4924 = [2959] ∧ (cutOf 4924).isSome ∧ predT 4922 = [4904, 4912, 4921] ∧ (cutOf 4922).isSome ∧ headOf 4921 ≤ 4904 ∧ headOf 4912 ≤ 4904 := by decide +kernel
theorem zero2918 : ∀ q < len, potOk (tab [(0, 248, 0), (1170, 1177, 0), (1184, 1189, 0), (2731, 2738, 0), (2739, 2910, 0)]) [(2918, 1)] q = true := tab_ok (by decide +kernel)
theorem epi_stands : (standLs.all fun p => taskLs.any (Nat.beq p) || [119, 146, 241, 364, 2758].any (Nat.beq p) || within [(5395, 5873), (5923, 5924)] p || Nat.beq (roleAt p / 2 ^ 16) 0) = true := by decide +kernel
theorem mark_line : soleOk 4908 4918 = true ∧ straightOk 4908 4918 = true ∧ together 4908 = true ∧ together 2918 = true ∧ together 4922 = true ∧ (line 4908).2.mask.isSome ∧ (line 4922).2.mask.isSome ∧
    (line 4904 = (some (4410, true), .bra 4922) ∧ look (bankAt 4904) 4410 = some (.binary (.setp .ne 32 false) (.binary (.add 32) (.var 284) (.lit 4294967288)) (.lit 0))) ∧ onceOk 2918 [4908] [(4909, 4924), (2910, 2919)] = true ∧ onceOk 2918 [4922] [(4923, 4924), (2910, 2919)] = true := by decide +kernel

namespace World
/-- After the letter that ends a pair's tasks no other comes. -/
theorem no_later {c c' n n' y : Nat} (h0 : Posted W c n 0 0) (h : Posted W c' n' 0 y) (hc : ld c = ld c') : n' ≤ n := by
  by_contra hn
  obtain ⟨u, iu, hT⟩ := h
  have hu : Sched u := ⟨hT.2.2.2.2.1, by have := hT.2.2.2.1; unfold rk; unfold ld at this; omega⟩
  have hld : ld u.1 = u.1.val := by have := hu.2; unfold rk at this; unfold ld; omega
  have T := W.way u
  have hpc : W.pc u iu = 2689 ∨ W.pc u iu = 2711 := hT.2.2.2.2.2.2.imp And.left And.left
  have ht := T.pot ends_tab hT.1.le (T.pc_lt hT.1) (a := 0) (by rcases hpc with h | h <;> rw [show (W.st u iu).pc = _ from h] <;> rfl)
  simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at ht
  have hn6 := hT.2.2.2.2.2.1
  obtain ⟨J, j1, j2, j3, j4⟩ := end_visit (n := n) hT.1.le hT.2.1 (by omega)
  have hJl := j1.trans hT.1
  have h27 := (sched_ways W.told_lanes hu hJl (hT.2.1.mono j1) j2 j4 (hc.trans (by rw [hld]; exact hT.2.2.2.1.symm)) h0).2 rfl
  -- the last round
  have never : ∀ x < (W.runs u).length, J + 1 ≤ x → W.pc u x ≠ 1270 := fun x hx h1 h2 => by
    have h3 : J + 1 < x := lt_of_le_of_ne h1 fun h => by rw [← h, h27] at h2; cases h2
    have h4 := T.leaves end_stays h3 hx (by rw [show (W.st u (J + 1)).pc = 2700 from h27]; simp) (by rw [show (W.st u x).pc = 1270 from h2]; rfl)
    have h5 : ∀ m ≤ (W.runs u).length, cnt (W.st u) len m = 0 := fun m => by
      induction m with
      | zero => intro _; rfl
      | succ m ih => intro hm; simp only [cnt]; rw [ih (by omega), ite_eq_right (Nat.ne_of_lt (T.pc_lt (by omega)))]
    rw [h5 x hx.le] at h4; omega
  have h6 : cnt (W.st u) 1270 iu = cnt (W.st u) 1270 (J + 1) := cnt_same j1 fun m h1 h2 => never m (h2.trans hT.1) h1
  have h7 : cnt (W.st u) 1270 (J + 1) = cnt (W.st u) 1270 J := (cnt_step j2 (by decide)).symm
  omega

theorem epi_count {v : Thread k} (hw : 8 ≤ wp v) (i : Nat) : rnd W v i = cnt (W.st v) 2918 i := by
  unfold rnd; rw [epi_lp hw]

/-- **A lane that comes to the next round's letter comes from line 4922**, if its round had a task of the first matrix. -/
theorem epi_end {v : Thread k} (hw : 8 ≤ wp v) {i c n b s : Nat} (hi : i < (W.runs v).length) (hp : W.Past v i) (hpc : W.pc v i = 2918) (hn : cnt (W.st v) 2918 i = n + 1) (hc : ld c = ld v.1) (hj : Job W c n 1 b s) :
    ∃ m < i, W.pc v m = 4922 ∧ cnt (W.st v) 2918 m = n + 1 := by
  have T := W.way v
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, -⟩ := round_text
  obtain ⟨s1, s2⟩ := T.stretch hi.le hpc (by decide)
  rw [p3] at s1 s2
  have g1 : W.pc v (i - 8) = 2910 := s2 8 (by decide)
  have back : ∀ {i q}, W.pc v i = q → q ≠ 0 → ∃ m, i = m + 1 := fun {i q} h h0 => by
    cases i with
    | zero => exact absurd (T.pc0.symm.trans h).symm h0
    | succ m => exact ⟨m, rfl⟩
  obtain ⟨m, hm⟩ := back g1 (by decide)
  rw [hm] at g1
  have hml : m < (W.runs v).length := by omega
  have c1 : cnt (W.st v) 2918 m = n + 1 := by
    rw [← hn]
    refine (cnt_same (by omega) fun q h1 h2 => ?_).symm
    rcases Nat.lt_or_eq_of_le h1 with h1 | h1
    · have := s2 (i - q) (by omega)
      rw [show i - (i - q) = q by omega] at this; rw [this]; omega
    · subst h1; intro h
      have hpr := came_from W hml g1 (by decide) p2
      rw [p1, show W.pc v m = 2918 from h] at hpr; revert hpr; decide
  have hpr := came_from W hml g1 (by decide) p2
  rw [p1] at hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
  rcases hpr with h | h | h
  · exfalso
    have := T.pot zero2918 hml.le (T.pc_lt hml) (a := 0) (by rw [show (W.st v m).pc = 2909 from h]; decide)
    simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this; omega
  · obtain ⟨r1, r2⟩ := at_head W hml.le h (by decide) p4 (by decide)
    refine ⟨m - 1, by omega, r1, ?_⟩
    rw [← c1]
    refine (cnt_same (by omega) fun q h1 h2 h3 => ?_).symm
    obtain rfl : q = m - 1 := by omega
    rw [show (W.st v (m - 1)).pc = 4922 from r1] at h3; cases h3
  · -- the other way
    exfalso
    obtain ⟨n0, u, iu, e1, e2, -⟩ := epi_task hml (hp.mono (by omega)) (.inr (by omega))
    rw [epi_count hw, c1] at e1
    obtain rfl : n0 = n := by omega
    have hk := post_pair ⟨u, iu, e2⟩ hj.1 hc.symm
    obtain ⟨x, x1, x2, x3⟩ := T.since_dom p5 hml.le (show within _ (W.pc v m) = true by rw [h]; decide) (T.pc_lt hml)
    have x2 : W.pc v x = 4924 := x2
    obtain ⟨y, rfl⟩ := back x2 (by decide)
    have hyl : y < (W.runs v).length := by omega
    have hpr := came_from W hyl x2 (by decide) p7
    rw [p6, List.mem_singleton] at hpr
    have h9 := (took_br hyl hpr kind_split.1 kind_split.2).1 (by rw [x2]; decide)
    have e5 : W.ρ v m 23460 = W.ρ v y 23460 := T.hold_ans (K := 2920) (k := 0) (by decide) (by decide) (by omega) hml.le fun q h1 h2 h3 => by
      rcases Nat.lt_or_eq_of_le h1 with h1 | h1
      · rcases Nat.lt_or_eq_of_le (show y + 1 ≤ q from h1) with h4 | h4
        · have := x3 q h4 h2.le; rw [h3] at this; revert this; decide
        · rw [← h4, show (W.st v (y + 1)).pc = 4924 from x2] at h3; cases h3
      · subst h1; rw [show (W.st v y).pc = 2959 from hpr] at h3; cases h3
    rw [e5] at hk
    simp only [Term.eval, hk] at h9
    exact h9 (by decide)

/-- Mates that are at line `K` in one round are there for the same time, if a round comes there once. -/
theorem round_one {t u : Thread k} (hm : Mate t u) {K H : Nat} {L : List (Nat × Nat)} (tK : together K = true) (mK : (line K).2.mask.isSome) (tH : together H = true) (once : onceOk H [K] L = true) (hL : within L K = false) {i j : Nat} (hi : i < (W.runs t).length) (hj : j < (W.runs u).length)
    (hp : W.Past t (i + 1)) (hp' : W.Past u (j + 1)) (h1 : W.pc t i = K) (h2 : W.pc u j = K) (hc : cnt (W.st t) H i = cnt (W.st u) H j) : cnt (W.st t) K i = cnt (W.st u) K j := by
  have key : ∀ {t u : Thread k} {i j : Nat}, Mate t u → i < (W.runs t).length → j < (W.runs u).length → W.Past t (i + 1) → W.Past u (j + 1) → W.pc t i = K → W.pc u j = K → cnt (W.st t) H i = cnt (W.st u) H j → ¬cnt (W.st t) K i < cnt (W.st u) K j := fun {t u i j} hm hi hj hp hp' h1 h2 hc hlt => by
    obtain ⟨x, x1, x2, x3⟩ := (W.way u).nth hlt
    have x2 : W.pc u x = K := x2
    have hxl : x < (W.runs u).length := x1.trans hj
    have hpx : W.Past u (x + 1) := hp'.mono (by omega)
    have hme := same_visit hm tK mK hi hxl hp hpx h1 x2 x3.symm
    have hT := (at_meet hm hi hxl (hp.mono (Nat.le_succ i)) (hpx.mono (Nat.le_succ x)) (by rw [h1]; exact mK) (by rw [x2]; exact mK) hme).2
    have h3 := (W.way u).leaves once x1 hj (by rw [show (W.st u x).pc = K from x2]; simp) (by rw [show (W.st u j).pc = K from h2]; exact hL)
    have := hT.cnt H tH; omega
  have a := key hm hi hj hp hp' h1 h2 hc
  have b := key hm.symm hj hi hp' hp h2 h1 hc.symm
  omega

/-- Where a lane of warp 8 that is at the end of such a round was elected, or not. -/
theorem at_vote {v : Thread k} (hw : wp v = 8) {m n : Nat} (hm : m < (W.runs v).length) (hp : W.Past v (m + 1)) (hpc : W.pc v m = 4922) (hn : cnt (W.st v) 2918 m = n + 1) : ∃ j, j + 3 ≤ m ∧ W.pc v j = 4908 ∧ W.pc v (j + 1) = 4909 ∧ cnt (W.st v) 2918 j = n + 1 := by
  have T := W.way v
  obtain ⟨-, -, -, -, -, -, -, p8, p9, p10, p11⟩ := round_text
  obtain ⟨x, rfl⟩ : ∃ x, m = x + 1 := by
    cases m with
    | zero => exact absurd (T.pc0.symm.trans hpc) (by decide)
    | succ x => exact ⟨x, rfl⟩
  have hx : x < (W.runs v).length := by omega
  have hpr := came_from W hx hpc (by decide) p9
  rw [p8] at hpr
  have go : ∀ {q}, W.pc v x = q → headOf q ≤ 4904 → 4912 ≤ q → q ≤ 4921 → ∃ j, j + 3 ≤ x + 1 ∧ W.pc v j = 4908 ∧ W.pc v (j + 1) = 4909 ∧ cnt (W.st v) 2918 j = n + 1 := fun {q} h h1 h2 h3 => by
    obtain ⟨s1, s2⟩ := T.stretch hx.le h (by unfold len; omega)
    have g1 := s2 (q - 4908) (by omega); have g2 := s2 (q - 4909) (by omega)
    refine ⟨x - (q - 4908), by omega, by rw [show W.pc v _ = _ from g1]; omega, by rw [show x - (q - 4908) + 1 = x - (q - 4909) by omega, show W.pc v _ = _ from g2]; omega, ?_⟩
    rw [← hn]
    refine (cnt_same (by omega) fun y y1 y2 => ?_).symm
    have := s2 (x - y) (by omega)
    rw [show x - (x - y) = y by omega] at this; rw [this]; omega
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
  rcases hpr with h | h | h
  · exfalso
    obtain ⟨-, -, -, -, -, -, -, ⟨l1, l2⟩, -⟩ := mark_line
    have h1 := (took_br hx h l1 l2).1 (by rw [hpc]; decide)
    have h4 : W.ρ v x 284 = wp v := (fit hx.le (hp.mono (by omega)) (by rw [h]; decide)).1.base 284 rfl
    simp only [Term.eval, op_add, op_ne, h4, hw] at h1
    exact h1 (by decide)
  · exact go h p11 (by decide) (by decide)
  · exact go h p10 (by decide) (by decide)

/-- **A warp 8 all of whose lanes have ended the round has made the round's mark.** -/
theorem mark_there (TN : Totals W N) {v : Thread k} (hw : wp v = 8) {n b s : Nat} (hj : Job W v.1 n 1 b s) (H : ∀ u, Mate v u → ∃ m, m < (W.runs u).length ∧ W.Past u (m + 1) ∧ W.pc u m = 4922 ∧ cnt (W.st u) 2918 m = n + 1) :
    ∃ w u m, Mate v u ∧ W.MarkAt b w u m ∧ cnt (W.st u) 2918 m = n + 1 := by
  obtain ⟨ok, hs, -⟩ := mark_line
  obtain ⟨x, c, -, m', -, hK, -, hne, -⟩ := sole_lines ok
  obtain ⟨u, u1, u2, u3⟩ := W.thread v.1.val (wp v) (led k d v) (W.set.cta v) (W.wp_lt v) (W.led_lt v)
  have hm : Mate v u := ⟨Fin.ext u1.symm, u2.symm⟩
  obtain ⟨m, d1, d2, d3, d4⟩ := H u hm
  obtain ⟨j, e1, e2, e3, e4⟩ := at_vote (u2.trans hw) d1 d2 d3 d4
  have hjl : j < (W.runs u).length := by omega
  have h10 := (elect_led hK hne hjl (d2.mono (by omega)) e2).trans ((W.led_mate hm).symm.trans u3.symm)
  have go := goes_on ok hs d1 (by rw [d3]; decide) e2 (by omega) (W.clean (d2.mono (by omega))) h10 (by decide)
  obtain ⟨f1, f2⟩ := go 10 (by decide)
  have f2 : W.pc u (j + 10) = 4918 := f2
  have hfl : j + 10 < (W.runs u).length := by omega
  have f3 : j + 10 < m := lt_of_le_of_ne f1 fun h => by rw [h, d3] at f2; cases f2
  have hpu : W.Past u (j + 10 + 1) := d2.mono (by omega)
  -- its round
  have f4 : cnt (W.st u) 2918 (j + 10) = n + 1 := by
    rw [← e4]
    refine cnt_same (by omega) fun y y1 y2 => ?_
    have := (go (y - j) (by omega)).2
    rw [show j + (y - j) = y by omega] at this; rw [show (W.st u y).pc = _ from this]; omega
  obtain ⟨n', b', s', g1, g2, g3, g4, g5, g6, g7⟩ := mark_at TN hfl (hpu.mono (Nat.le_succ _)) f2
  rw [epi_count (by omega)] at g4
  obtain rfl : n' = n := by omega
  have hb : b' = b := post_pair g5.2.1 hj.2.1 (by rw [hm.1])
  subst hb
  obtain ⟨-, h64, h16⟩ := buf_room W
  have hr := List.getElem?_eq_getElem hfl
  have hv : Valid (env k d u) (W.st u (j + 10)) (W.runs u)[j + 10] (W.st u (j + 10 + 1)) := by
    rcases (W.nx hr).next with hv | hf
    · exact hv
    · have := W.fine_all TN hr (hpu _ (Nat.lt_succ_self _)); rw [hf.fail] at this; cases this
  obtain ⟨u0, y, k1, k2⟩ := one_red' W hr hv ((congrArg line f2).trans line4918.1) g6 (by omega) (by omega) (by omega) (by decide)
  obtain ⟨e, he⟩ := hpu _ (Nat.lt_succ_self _) ((own_of hr).2 (by rw [k2]; rfl) : ownAt W.runs u (j + 10) 0 0 = some _)
  obtain ⟨-, b'', x'', n'', z, i1, i2, i3⟩ := mark_ev he (by simp) f2
  rw [he] at i3
  have i4 : b'' = b' := by
    have h := congrArg (fun y => match y with | Event.own _ _ _ (.acc ⟨fp, _⟩) => fp | _ => []) i3
    simp only at h
    obtain ⟨l0, m1, m2⟩ := (gl_at W (v := bufA k + 8426240 + 8 * b') (w := 8) (by omega) (by omega)).2 0 (by decide)
    have m3 : l0 ∈ W.marks b'' := h ▸ List.mem_of_getElem? m1
    obtain ⟨j9, m4, m5⟩ := marks_mem i1 m3
    have := KLaunch.allocLoc_inj m2 m5; omega
  subst i4
  exact ⟨e, u, j + 10, hm, ⟨f2, x'', n'', by rw [he, i3]⟩, f4⟩

variable (S : W.Stopped)
include S

/-- **A warp of the epilogue comes to the end of a round** with a task of the first matrix, if every lane of it that halts at a task's wait has. -/
theorem epi_through {v : Thread k} (hw : 8 ≤ wp v) {c n b s : Nat} (hc : ld c = ld v.1) (hj : Job W c n 1 b s)
    (H : ∀ {u iu}, Mate v u → W.Real u iu → n + 2 ≤ rnd W u iu ∨ rnd W u iu = n + 1 ∧ W.pc u iu = 2918) :
    ∃ m, m < (W.runs v).length ∧ W.Past v (m + 1) ∧ W.pc v m = 4922 ∧ cnt (W.st v) 2918 m = n + 1 := by
  have R : ∀ W : World k d C, Totals W (rowsOf C (rows k)) := told_all_right
  -- who has come to the next letter
  have ends : ∀ {u : Thread k} {i : Nat}, 8 ≤ wp u → ld c = ld u.1 → i < (W.runs u).length → W.Past u i → (n + 2 ≤ rnd W u i ∨ rnd W u i = n + 1 ∧ W.pc u i = 2918) →
      ∃ m, m < i ∧ m < (W.runs u).length ∧ W.Past u (m + 1) ∧ W.pc u m = 4922 ∧ cnt (W.st u) 2918 m = n + 1 := fun {u i} hw hc hi hp h => by
    obtain ⟨x, x1, x2, x3⟩ : ∃ x ≤ i, W.pc u x = 2918 ∧ cnt (W.st u) 2918 x = n + 1 := by
      rw [epi_count hw] at h
      rcases h with h | ⟨h, h'⟩
      · obtain ⟨x, x1, x2, x3⟩ := (W.way u).nth (show n + 1 < cnt (W.st u) 2918 i by omega)
        exact ⟨x, x1.le, x2, x3⟩
      · exact ⟨i, le_rfl, h', h⟩
    obtain ⟨m, m1, m2, m3⟩ := epi_end hw (by omega) (hp.mono x1) x2 x3 hc hj
    exact ⟨m, by omega, by omega, hp.mono (by omega), m2, m3⟩
  -- who stands for good
  have key : ∀ {u : Thread k} {i : Nat}, Mate v u → W.Stands u i → ∃ m, m < i ∧ m < (W.runs u).length ∧ W.Past u (m + 1) ∧ W.pc u m = 4922 ∧ cnt (W.st u) 2918 m = n + 1 := fun {u i} hm hs => by
    have hwu : 8 ≤ wp u := hm.2 ▸ hw
    have hcu : ld c = ld u.1 := by rw [← hm.1]; exact hc
    refine ends hwu hcu hs.lt hs.past ?_
    have hin := stands_in hs
    have h1 := List.all_eq_true.1 epi_stands _ hin
    simp only [Bool.or_eq_true] at h1
    rcases h1 with ((h1 | h1) | h1) | h1
    · obtain ⟨p, h2, h3⟩ := List.any_eq_true.1 h1
      rw [Nat.beq_eq] at h3; subst h3
      rcases hs with ⟨j, a, h4, h5⟩ | h4
      · exact H hm ⟨h2, j, a, h4, h5⟩
      · rw [h4.2.2] at h2; exact absurd h2 (by decide)
    · exfalso
      obtain ⟨p, h2, h3⟩ := List.any_eq_true.1 h1
      rw [Nat.beq_eq] at h3; subst h3
      have hr := hs.resolve_right fun h4 => by rw [h4.2.2] at h2; exact absurd h2 (by decide)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with h2 | h2 | h2 | h2 | h2
      · exact not_open S R (by simp [h2]) hr
      · exact not_open S R (by simp [h2]) hr
      · exact not_open S R (by simp [h2]) hr
      · exact no_first S R (.inl h2) hr
      · exact no_first S R (.inr h2) hr
    · have hS : exitS u = [(5395, 5873), (5923, 5924)] := by
        unfold exitS exitOf
        rw [show Nat.beq (wp u) 4 = false by rw [beq_dec]; simp; omega, show Nat.beq (wp u) 5 = false by rw [beq_dec]; simp; omega, show Nat.beq (wp u) 6 = false by rw [beq_dec]; simp; omega]; rfl
      obtain ⟨n0, -, e1, e2, -⟩ := heard_end (t := u) ⟨by omega, by omega⟩ hs.lt.le hs.past (by rw [hS]; exact h1)
      have h2 := no_later e2 hj.1 hcu.symm
      have h3 : n ≠ n0 := by
        rintro rfl
        have := post_pair e2 hj.1 hcu.symm; cases this
      left; omega
    · exfalso
      rw [Nat.beq_eq] at h1
      have h2 := role hs.lt hs.past ((by decide : ∀ p ∈ standLs, 24 ≤ p) _ hin)
      rw [Nat.testBit_lt_two_pow ((show roleAt (W.pc u i) < 2 ^ 16 by omega).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))] at h2; cases h2
  obtain ⟨-, -, t1, t2, t3, -, t4, -, -⟩ := mark_line
  rcases S.stands v with ⟨h1, h2⟩ | ⟨i, j, a, h⟩
  · obtain ⟨j, g1, g2, -⟩ := (W.way v).nth (left_by R h1 h2)
    obtain ⟨m, -, hm⟩ := key ⟨rfl, rfl⟩ (.inr ⟨g1, h1.mono g1.le, g2⟩)
    exact ⟨m, hm⟩
  · by_cases hat : W.AtMeet v i a
    · obtain ⟨u, iu, ju, au, g1, g2, g3, g4⟩ := mate_halts S R _ h hat rfl
      obtain ⟨m, m0, m1, m2, m3, m4⟩ := key g1 (.inl ⟨_, _, g2, g3⟩)
      have h1 := g4 4922 t3
      have h2 := (W.way u).cnt_mono (K := 4922) (show m + 1 ≤ iu from m0)
      simp only [cnt, show (W.st u m).pc = 4922 from m3, ite_true] at h2
      obtain ⟨x, x1, x2, x3⟩ := (W.way v).nth (show cnt (W.st u) 4922 m < cnt (W.st v) 4922 i by omega)
      have x2 : W.pc v x = 4922 := x2
      have hxl : x < (W.runs v).length := x1.trans h.lt
      have hpx : W.Past v (x + 1) := h.past.mono x1
      have hme := same_visit g1 t3 t4 hxl m1 hpx m2 x2 m3 x3
      have hT := (at_meet g1 hxl m1 (hpx.mono (Nat.le_succ x)) (m2.mono (Nat.le_succ m)) (by rw [x2]; exact t4) (by rw [m3]; exact t4) hme).2
      exact ⟨x, hxl, hpx, x2, (hT.cnt 2918 t2).trans m4⟩
    · obtain ⟨m, -, hm⟩ := key ⟨rfl, rfl⟩ (.inl ⟨_, _, h, hat⟩)
      exact ⟨m, hm⟩
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.no_later
#print axioms Lachesis.MegaMoe.World.epi_end
#print axioms Lachesis.MegaMoe.World.epi_through
#print axioms Lachesis.MegaMoe.World.mark_there
