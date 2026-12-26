import Kernels.MegaMoeEightGpus.Jobs14

/-! # A consumer leaves its loop by the end's letter -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Arith Look Finset

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

theorem byes_low : ∀ D ∈ byes.map (·.2.2), ∀ x ∈ D, x.2 ≤ tlen := by decide
theorem within_low {p : Nat} : ∀ D ∈ byes.map (·.2.2), within D p = true → p < tlen := fun D hD h => by
  obtain ⟨x, h1, h2⟩ := List.any_eq_true.1 h
  have := byes_low D hD x h1
  simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h2; omega

namespace World
/-- Where a consumer has left its loop: at the branch behind a kind that is 0. -/
theorem left_loop {v : Thread k} (hc : Con v) {I : Nat} (hI : I < (W.runs v).length) (hp : W.Past v I) (hpc : W.pc v I ∈ barLs 9) :
    ∃ L b D m, (L, b, D) ∈ byes ∧ m < I ∧ W.pc v m = b ∧ W.ρ v m (ans L 0) % 2 ^ 32 = 0 ∧ (L = 1223 ∧ wp v = 4 ∨ L = 1638 ∧ wp v = 5 ∨ (L = 2101 ∨ L = 2492) ∧ wp v = 6 ∨ L = 3438 ∧ 8 ≤ wp v) := by
  have T := W.way v
  have by_dom : ∀ {L b D i}, (L, b, D) ∈ byes → i ≤ I → within D (W.pc v i) = true → ∃ m < i, W.pc v m = b ∧ within D (W.pc v (m + 1)) = true := fun {L b D i} hx hiI hin => by
    obtain ⟨-, t2, -⟩ := bye_text _ hx
    obtain ⟨m, a1, a2, a3⟩ := T.since_dom t2 (show i ≤ _ by omega) hin (within_low _ (List.mem_map.2 ⟨_, hx, rfl⟩) hin)
    exact ⟨m, a1, a2, a3 (m + 1) (Nat.lt_succ_self m) a1⟩
  have zero : ∀ {L b q m}, brOk b q (isEnd L) = true → m < (W.runs v).length → W.pc v m = b → W.pc v (m + 1) ≠ b + 1 → W.ρ v m (ans L 0) % 2 ^ 32 = 0 := fun {L b q m} hb hm h h' => by
    obtain ⟨r, l1, l2⟩ := brOk_is hb
    have h2 := (took_br hm h l1 l2).1 h'
    simp only [isEnd, Term.eval, op_eq] at h2
    by_contra h3
    exact h2 (ite_eq_right (by simpa using h3))
  obtain ⟨b1, b2, b3, b4, b5⟩ := bye_brs
  rcases bar_ends hI hp hpc with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
  · obtain ⟨m, a, b, c⟩ := by_dom (.head _) le_rfl (by rw [h]; rfl)
    have c := inn.1 c
    refine ⟨_, _, _, m, .head _, a, b, ?_, .inl ⟨rfl, h'⟩⟩
    obtain ⟨r, l1, l2⟩ := brOk_is b1
    have h2 := (took_br (show m < _ by omega) b l1 l2).2 (by omega)
    simp only [Term.eval, op_ne] at h2
    by_contra h3
    rw [ite_eq_left (by simpa using h3)] at h2; cases h2
  · obtain ⟨m, a, b, c⟩ := by_dom (.tail _ (.head _)) le_rfl (by rw [h]; rfl)
    have c := inn.1 c
    exact ⟨_, _, _, m, .tail _ (.head _), a, b, zero b2 (by omega) b (by omega), .inr (.inl ⟨rfl, h'⟩)⟩
  · obtain ⟨g1, g2, -, -⟩ := to_head W hI.le h (by decide)
    rw [in2392.1] at g1 g2
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (not_first W (t := v) (i := I - (2392 - 2390)) (by rw [g2]; decide))
    rw [hn] at g2
    have hpr := came_from W (show n < _ by omega) g2 (by decide) (by decide) in2392.2.2
    rw [in2392.2.1] at hpr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
    have go : within [(2377, 2390)] (W.pc v n) = true → ∃ L b D m, (L, b, D) ∈ byes ∧ m < I ∧ W.pc v m = b ∧ W.ρ v m (ans L 0) % 2 ^ 32 = 0 ∧ (L = 1223 ∧ wp v = 4 ∨ L = 1638 ∧ wp v = 5 ∨ (L = 2101 ∨ L = 2492) ∧ wp v = 6 ∨ L = 3438 ∧ 8 ≤ wp v) := fun h3 => by
      obtain ⟨m, a, b, c⟩ := by_dom (.tail _ (.tail _ (.head _))) (show n ≤ I by omega) h3
      have c := inn.1 c
      exact ⟨_, _, _, m, .tail _ (.tail _ (.head _)), by omega, b, zero b3 (by omega) b (by omega), .inr (.inr (.inl ⟨.inl rfl, h'⟩))⟩
    rcases hpr with h3 | h3 | h3
    · exact go (by rw [h3]; rfl)
    · exact go (by rw [h3]; rfl)
    · exact ⟨_, _, _, n, .tail _ (.tail _ (.tail _ (.head _))), by omega, h3, zero b4 (by omega) h3 (by rw [g2]; decide), .inr (.inr (.inl ⟨.inr rfl, h'⟩))⟩
  · exact absurd h' hc.2
  · obtain ⟨m, a, b, c⟩ := by_dom (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) le_rfl (by rw [h]; rfl)
    have c := inn.1 c
    exact ⟨_, _, _, m, .tail _ (.tail _ (.tail _ (.tail _ (.head _)))), a, b, zero b5 (by omega) b (by omega), .inr (.inr (.inr ⟨rfl, h'⟩))⟩

theorem fore_of {t : Thread k} {i : Nat} {a : List (Nat × Nat × Int)} (h : ∀ q < tlen, potOk (tab a) [(1286, 1), (2392, 1), (3247, 1), (5774, 1), (6485, 1)] q = true) (hi : i ≤ (W.runs t).length) (hl : W.pc t i < tlen) (ha : tab a (W.pc t i) = some 0) : cntL (barLs 9) (W.st t) i = 0 := by
  have h1 := (W.way t).pot h hi (a := 0) hl ha
  simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h1
  rw [cnt_nine]; omega
/-- A consumer's load of the kind is before the farewell. -/
theorem fore_load {v : Thread k} {r : Nat} (hr : r ≤ (W.runs v).length) (h : W.pc v r = 1223 ∧ wp v = 4 ∨ W.pc v r = 1638 ∧ wp v = 5 ∨ (W.pc v r = 2101 ∨ W.pc v r = 2492) ∧ wp v = 6 ∨ W.pc v r = 3438 ∧ 8 ≤ wp v) : Fore W v r := by
  obtain ⟨f1, f2, f3, f4, f5⟩ := fore_loads
  have no : W.pc v r ∉ barLs 9 := by simp only [barLs, List.mem_cons, List.not_mem_nil, or_false]; omega
  unfold Fore
  rw [ite_eq_right (by omega)]
  rcases h with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h | h, h'⟩ | ⟨h, h'⟩
  · rw [ite_eq_left (by omega)]; exact ⟨fore_of f1 hr (by rw [h]; decide) (by rw [h]; decide), no⟩
  · rw [ite_eq_left (by omega)]; exact ⟨fore_of f2 hr (by rw [h]; decide) (by rw [h]; decide), no⟩
  · rw [ite_eq_left (by omega)]; exact ⟨fore_of f3 hr (by rw [h]; decide) (by rw [h]; decide), no⟩
  · rw [ite_eq_left (by omega)]; exact ⟨fore_of f4 hr (by rw [h]; decide) (by rw [h]; decide), no⟩
  · rw [ite_eq_right (by omega)]
    have h1 := (W.way v).pot f5 hr (a := 0) (by change W.pc v r < _; rw [h]; decide) (by change tab _ (W.pc v r) = _; rw [h]; decide)
    simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h1
    exact ⟨by omega, by omega⟩

/-- **A consumer comes to its barrier from the end's letter**, which it reads before the farewell. -/
theorem read_end {v : Thread k} (hc : Con v) {I : Nat} (hI : I < (W.runs v).length) (hp : W.Past v I) (hpc : W.pc v I ∈ barLs 9) :
    ∃ (r n : Nat) (u : Thread k) (iu : Nat) (e : W.E) (j : Nat) (y : Ev Loc), W.H.ev e = .own v (v, r) j y ∧ Fore W v r ∧ rnd W v r = n + 1 ∧ W.Told8 v.1 n 0 0 u iu := by
  have T := W.way v
  obtain ⟨L, b, D, m, hx, m1, m2, h0, hw⟩ := left_loop hc hI hp hpc
  obtain ⟨⟨t1, t2, t3, t4⟩, -, t6⟩ := bye_text _ hx
  simp only at t1 t2 t3 t4 t6
  have hm : m < (W.runs v).length := by omega
  have hdm : ∀ d < 8, W.ρ v m (ans L d) = (((Instr.dsts (line L).2)[d]?).bind (W.st v (m - (b - L) + 1)).regs).getD 0 := by
    obtain ⟨-, -, a3, a4⟩ := ans_seen W hm m2 t1 t2
    exact a4
  obtain ⟨a1, a2, a3, -⟩ := ans_seen W hm m2 t1 t2
  have hL : L ∈ [1223, 1638, 2101, 2492, 3438] := by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  generalize m - (b - L) = r at *
  have r2 : W.pc v r = L := a3
  -- the load
  have hln := List.all_eq_true.1 bye_lines _ hL
  split at hln
  swap
  · cases hln
  rename_i ds a hl
  rw [blt_dec, decide_eq_true_eq] at hln
  obtain ⟨⟨L', x', mm, aa⟩, i1, i2⟩ := List.any_eq_true.1 t6
  simp only [Bool.and_eq_true, Nat.beq_eq, blt_dec, decide_eq_true_eq] at i2
  obtain ⟨⟨rfl, rfl⟩, i3⟩ := i2
  have hd0 : (Instr.dsts (line L').2)[0]? = some ds[0] := by rw [hl]; exact List.getElem?_eq_getElem hln
  obtain ⟨n, y, u, iu, k1, k2, k3⟩ := read_task i1 a1 (hp r (by omega)) (hp.mono (by omega)) r2 (j := 0) i3 hd0 (by decide)
  have hy : y = 0 := by
    have h1 := hdm 0 (by decide)
    rw [hd0, Option.bind_some, k2] at h1
    have h1 : W.ρ v m (ans L' 0) = y := h1
    rw [h1, Nat.mod_eq_of_lt (told_lt k3)] at h0; exact h0
  subst hy
  -- its event
  obtain ⟨e, z, he⟩ : ∃ (e : W.E) (z : Ev Loc), W.H.ev e = .own v (v, r) 0 z := by
    have hr := List.getElem?_eq_getElem a1
    have N' := W.nx hr
    have hls : line (W.st v r).pc = _ := (congrArg line r2).trans hl
    have : ∃ z, ((W.runs v)[r].own[0]?).bind (·[0]?) = some z := by
      rcases N'.next with h | h
      · obtain ⟨v', ls, u', pk, -, g2, g3, -⟩ := N'.rec_ld hls h
        have : 0 < ls.length := by
          have hne : ls ≠ [] := by
            rintro rfl
            obtain ⟨n0, hn0⟩ : ∃ n0, ds.length = n0 + 1 := ⟨ds.length - 1, by omega⟩
            rw [hn0] at g2
            simp only [Env.elems, Option.bind_eq_bind, Option.bind_eq_some_iff, List.range_succ_eq_map, List.mapM_cons, Option.pure_def] at g2
            simp at g2
          exact List.length_pos_iff.2 hne
        rw [g3]
        obtain ⟨l0, ls', rfl⟩ := List.exists_cons_of_length_pos this
        exact ⟨_, rfl⟩
      · rw [(N'.fails hls h).1]; exact ⟨_, rfl⟩
    obtain ⟨z, hz⟩ := this
    obtain ⟨e, he⟩ := hp r (by omega) ((own_of (runs := W.X.all) hr).2 hz : ownAt W.X.all v r 0 0 = some z)
    exact ⟨e, z, he⟩
  exact ⟨r, n, u, iu, e, 0, z, he, fore_load a1.le (by rw [r2]; exact hw), k1, k3⟩
end World
end Lachesis.MegaMoeEightGpus
