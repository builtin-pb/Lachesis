import Kernels.MegaMoeEightGpus.DataRing
import Kernels.MegaMoeEightGpus.DataFrom

/-! # In a whole run all of a seated row is stored -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Num

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t u : Thread k} {i j p q x c : Nat}

/-- An add of a row is there. -/
theorem add_there (hx : k.prog.Executes W.X.all W.H) (TN : ToldAll W) (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 776) : ∃ a y, W.H.ev a = .own t (t, i) 0 y := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  have hl : line (W.st t i).pc = (none, .red (.strong (.relaxed, .release) .gpu) (.sp .global) 4 1 (.alu (.add 32)) (.disp 598 64 0) [.reg 600]) := (congrArg line hpc).trans rfl
  obtain ⟨told, pick, h⟩ := N.step_of hl (done_valid TN hi (W.done_of hx t i))
  simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨a, -, ls, h2, ys, -, -, -, h3, -⟩ := h
  have hlen : ls.length = 1 := by
    unfold Env.elems at h2
    obtain ⟨_, -, h2⟩ := Option.bind_eq_some_iff.1 h2
    have := (Front.mapM_getElem? h2).1
    simpa using this
  obtain ⟨l, rfl⟩ := List.length_eq_one_iff.1 hlen
  obtain ⟨e, he⟩ := W.done_of hx t i ((own_of (List.getElem?_eq_getElem hi)).2 (by rw [← h3]; rfl) : ownAt W.X.all t i 0 0 = some _)
  exact ⟨e, _, he⟩

theorem seed_joins : predT 710 = [700, 709] ∧ predT 722 = [711, 721] ∧ (cutOf 710).isSome ∧ (cutOf 722).isSome ∧ line 700 = (some (527, true), .bra 710) ∧ line 711 = (some (552, true), .bra 722) ∧ headOf 757 ≤ 743 ∧
    ((look (bankAt 700) 527).any fun t => sameT (strip t) (.binary (.setp .gt 32 false) (.var 2) (.lit 55))) = true ∧ ((look (bankAt 711) 552).any fun t => sameT (strip t) (.binary (.setp .gt 32 false) (.binary (.add 32) (.var 2) (.lit 32)) (.lit 55))) = true := by decide +kernel

/-- **All that belongs to a seated row is stored**, in a run that ends. -/
theorem ring_written (F : Finished W) (G : RingFacts W) (A : Sits W false p q x c) :
    (∀ z < 7168, ∃ w, W.Mine w ∧ W.H.Writes w ∧ W.H.In w (buf k (At.row + 7168 * p + z))) ∧
    (∀ a < 224, ∃ w, W.Mine w ∧ W.H.Writes w ∧ W.H.In w (buf k (ring.scaleAt At.rowScale p a))) ∧
    ∀ b < 4, ∃ w, W.Mine w ∧ W.H.Writes w ∧ W.H.In w (buf k (1492753152 + 4 * p + b)) := by
  obtain ⟨t, i, a1, a2, a3, a4, -, -, -⟩ : ∃ (u : Thread k) (i : Nat), i < (W.runs u).length ∧ W.Past u i ∧ W.pc u i = 776 ∧ W.place u i = p ∧ rankT.eval (W.ρ u i) = q ∧ W.ρ u i (ans 623 0) = 6 * x + c + 1 ∧ c < 6 := A
  obtain ⟨a, y, ha⟩ := add_there F.runs G.told a1 a2 a3
  have ca := add_plain ha a3
  have hp : p < 122880 := by rw [← a4]; exact G.low a1 a2 (by omega)
  have full : ∀ (u : Thread k) (n : Nat), W.Past u n := fun u n j _ => W.done_of F.runs u j
  have same : ∀ {u : Thread k} {j : Nat}, j < (W.runs u).length → 643 ≤ W.pc u j ∧ W.pc u j < 777 → Mate u t → trn W u j = trn W t i → W.place u j = p := fun {u j} h1 h2 h3 h4 => by
    -- both lanes have the row of the turn, and so its place
    exact (G.same h1 a1 (full u j) a2 h2 (by omega) h3 h4).trans a4
  obtain ⟨p1, p2, c1, c2, l1, l2, hh, t1, t2⟩ := seed_joins
  -- a word that a lane stores
  have word : ∀ {u : Thread k} {j o : Nat}, j < (W.runs u).length → W.pc u j ∈ pullSt → Lane (W.pc u j) (ln u) → Mate u t → trn W u j = trn W t i → putAt (W.pc u j) (ln u) p ≤ o → o < putAt (W.pc u j) (ln u) p + 4 → ∃ w, W.Mine w ∧ W.H.Writes w ∧ W.H.In w (buf k o) := fun {u j o} h1 h2 h3 h4 h5 h6 h7 => by
    obtain ⟨w, hw⟩ := G.puts h1 (full u j) (W.done_of F.runs u j) h2 h3
    have hr : 643 ≤ W.pc u j ∧ W.pc u j < 777 := by have := h2; simp only [pullSt, List.mem_cons, List.not_mem_nil, or_false] at this; omega
    rcases hw with ⟨h, -⟩ | ⟨-, z, hw, -⟩
    · exact absurd (h ▸ h2) (by decide)
    rw [same h1 hr h4 h5] at hw
    refine ⟨w, ⟨u, by simp [Exec.thOf, hw]⟩, by simp [Exec.Writes, Exec.acc?, hw, Op.writes, Op.mapR], ?_⟩
    unfold Exec.In; rw [fp_word W.set.gpu hw]
    exact mem_word.2 ⟨o - putAt (W.pc u j) (ln u) p, by omega, by unfold buf bufOf; rw [Nat.add_sub_cancel' h6]⟩
  -- a lane at the turn's end has been at each join
  have join : ∀ {l : Nat}, l < 32 → ∃ (u : Thread k) (J : Nat), Mate u t ∧ ln u = l ∧ J < (W.runs u).length ∧ W.pc u J = 761 ∧ trn W u J = trn W t i ∧ ∀ {P : Nat}, 643 ≤ P → P ≤ 761 → P ∉ turnSkip → P < 761 → ∃ j, j + 1 < (W.runs u).length ∧ W.pc u (j + 1) = P ∧ trn W u j = trn W t i := fun {l} hl => by
    obtain ⟨u, u1, u2, u3⟩ := W.thread t.1.val (wp t) l (W.set.cta t) (W.wp_lt t) hl
    have hm : Mate u t := ⟨Fin.ext u1, u2⟩
    obtain ⟨J, b1, b2, b3, b4, -⟩ := end_heard hm ha ca le_rfl (by omega)
    refine ⟨u, J, hm, u3, b1, b3, b4, fun {P} h1 h2 h3 h4 => ?_⟩
    obtain ⟨j, g1, g2, g3⟩ := turn_back (W := W) (t := u) (p := P) (by omega) h3 b1.le (by omega) (by omega)
    obtain ⟨m, rfl⟩ := stepped (W := W) g2 (by omega) (by omega)
    refine ⟨m, by omega, g2, ?_⟩
    have hback := came_from W (j := m) (by omega) g2 (by unfold tlen; omega) (by omega)
    rw [← b4]
    refine (W.way u).cnt_same (by omega) fun n n1 n2 n3 => ?_
    have n3 : W.pc u n = 777 := n3
    rcases Nat.lt_trichotomy n (m + 1) with h | h | h
    · -- the line before: not the turn's end, since the climb begins in the turn
      obtain rfl : n = m := by omega
      have := (W.way u).goes (i := n) (by omega)
      rcases this with g | ⟨g, -⟩
      · have g : W.pc u (n + 1) = _ := g
        rcases (W.way u).code.cases with ⟨h5, -⟩ | ⟨h5, -⟩ <;> omega
      · rw [show (W.st u n).pc = 777 from n3, turn_ends, List.mem_singleton] at g
        have g : W.pc u (n + 1) = 778 := g
        omega
    · subst h; omega
    · have := g3 n h (by omega); omega
  refine ⟨fun z hz => ?_, fun a' ha' => ?_, fun b hb => ?_⟩
  · obtain ⟨u, j, g1, g2, g3, g4, g5, g6⟩ := lone_done (K := 726) (p := 757) (B := 761) (by decide) ha ca le_rfl (by omega) (by omega)
    have hr := out_rec g3 g4 g2 (done_valid G.told g3 g5)
    obtain ⟨ls, u0, hr, -⟩ := hr
    obtain ⟨e0, he0⟩ := g5 ((own_of (List.getElem?_eq_getElem g3)).2 (by rw [hr]; rfl) : ownAt W.X.all u j 0 0 = some (.issue .bulkGroup))
    obtain ⟨r, w, u1, -, d2, -⟩ := copied_out G.told g2 he0
    rw [same g3 (by omega) g1 g6, Nat.mod_eq_of_lt hp] at d2
    refine ⟨w, ⟨u, by simp [Exec.thOf, d2, he0]⟩, by simp [Exec.Writes, Exec.acc?, d2, Op.writes], ?_⟩
    unfold Exec.In; rw [World.fp_unit d2, bufRun_fp W.set W.set.gpu]
    exact List.mem_map.2 ⟨z, List.mem_range.2 hz, rfl⟩
  · have hsc := scr_lt (show p % 192 < 192 from Nat.mod_lt _ (by decide))
    have e0 : ring.scaleAt At.rowScale p a' = 1272552192 + 4 * (983040 * (a' / 4) + 256 * (p / 192) + scr (p % 192)) + a' % 4 := by
      show At.rowScale + (4 * (983040 * (a' / 4) + (256 * (p / 192) + turn (p % 192))) + a' % 4) = _
      unfold MegaMoeEightGpus.turn scr At.rowScale; omega
    rw [e0]
    by_cases h32 : a' / 4 < 32
    · obtain ⟨u, J, hm, hl, -, -, -, H⟩ := join h32
      obtain ⟨j, f1, f2, f3⟩ := H (P := 710) (by decide) (by decide) (by decide) (by decide)
      have hpr := came_from W (by omega) f2 (by decide) (by decide) c1
      rw [p1] at hpr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
      have h709 : W.pc u j = 709 := hpr.resolve_left fun h => by
        obtain ⟨tm, e1, e2⟩ := (Option.any_eq_true _ _).1 t1
        have := (took_br (by omega) h l1 e1).1 (by rw [f2]; decide)
        rw [← strip_eval, sameT_eq e2] at this
        have e3 : W.ρ u j 2 = a' / 4 := (ln_num (by omega)).trans hl
        simp only [Term.eval, op_gt, e3] at this
        exact this (ite_eq_right (by omega))
      refine word (u := u) (j := j) (by omega) (by rw [h709]; decide) ⟨by omega, fun h => by omega⟩ hm f3 ?_ ?_ <;> rw [h709, hl] <;> simp only [putAt] <;> omega
    · obtain ⟨u, J, hm, hl, -, -, -, H⟩ := join (l := a' / 4 - 32) (by omega)
      obtain ⟨j, f1, f2, f3⟩ := H (P := 722) (by decide) (by decide) (by decide) (by decide)
      have hpr := came_from W (by omega) f2 (by decide) (by decide) c2
      rw [p2] at hpr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
      have h721 : W.pc u j = 721 := hpr.resolve_left fun h => by
        obtain ⟨tm, e1, e2⟩ := (Option.any_eq_true _ _).1 t2
        have := (took_br (by omega) h l2 e1).1 (by rw [f2]; decide)
        rw [← strip_eval, sameT_eq e2] at this
        have e3 : W.ρ u j 2 = a' / 4 - 32 := (ln_num (by omega)).trans hl
        simp only [Term.eval, op_gt, op_add, e3] at this
        exact this (ite_eq_right (by omega))
      refine word (u := u) (j := j) (by omega) (by rw [h721]; decide) ⟨by omega, fun h => by omega⟩ hm f3 ?_ ?_ <;> rw [h721, hl] <;> simp only [putAt] <;> omega
  · obtain ⟨u, j, g1, g2, g3, g4, g5, g6⟩ := lone_done (K := 726) (p := 757) (B := 761) (by decide) ha ca le_rfl (by omega) (by omega)
    obtain ⟨f1, f2, f3, f4⟩ := (W.way u).at_ (q := 743) g3.le g2 (by decide) hh (by decide)
    have f2 : W.pc u (j - (757 - 743)) = 743 := f2
    have hln := ln_lt u
    refine word (u := u) (j := j - (757 - 743)) (by omega) (by rw [f2]; decide) ⟨hln, fun h => by omega⟩ g1 ?_ ?_ ?_
    · rw [← g6]
      refine (W.way u).cnt_same (by omega) fun m m1 m2 hm => ?_
      have hm : W.pc u m = 777 := hm
      obtain ⟨-, f5, -⟩ := (W.way u).at_ (q := 743 + (m - (j - (757 - 743)))) g3.le g2 (by decide) (by omega) (by omega)
      have f5 : W.pc u (j - (757 - (743 + (m - (j - (757 - 743)))))) = 743 + (m - (j - (757 - 743))) := f5
      rw [show j - (757 - (743 + (m - (j - (757 - 743))))) = m by omega, hm] at f5
      omega
    all_goals rw [f2]; simp only [putAt]; omega
end Lachesis.MegaMoeEightGpus
