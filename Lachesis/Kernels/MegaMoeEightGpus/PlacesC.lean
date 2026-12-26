import Kernels.MegaMoeEightGpus.PlacesX

/-! # What a kernel that has ended leaves in the tiles' words: zeros

A tile has four words (`tileTabs`): the rows counted (776), a counter that nobody reads (5186), the slices multiplied (5183), the slices read (5205). Each of these lines writes the word of a tile that some expert has, before the farewell; and the block of the tile's expert clears all four behind it (895–961). -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

local notation "Nr" => rowsFor k C

/-- A task's tile, among the ring's 640. -/
def markT : Term := .binary (.sub 32) (.var 27612) (.binary (.mulLo 32) (.binary (.shr 32 false) (.binary (.mulHi 32 false) (.var 27612) (.lit 3435973837)) (.lit 9)) (.lit 640))
def markAt (o : Nat) (two : Bool) : Term := .disp (.binary (.add 64) (bif two then .binary (.add 64) (.binary (.add 64) (.var 1036) (.binary (.mulWide 32 false) markT (.lit 4))) (.binary (.mulWide 32 false) markT (.lit 4)) else .binary (.add 64) (.var 1036) (.binary (.mulWide 32 false) markT (.lit 4))) (.lit o)) 64 0
/-- The lines of the epilogue that mark a tile: the word's size, the table, the operands. -/
def marksL : List (Nat × Nat × Nat × Bool × Nat × Nat) := [(5183, 8426240, 8, true, 4603, 4605), (5186, 4231936, 4, false, 4606, 4607), (5205, 16814848, 4, false, 4618, 4619)]
theorem marks_ok : (marksL.all fun (p, o, s, two, a, b) => (match line p with | (none, .red (.strong (.relaxed, _) .gpu) (.sp .global) s' 1 (.alu f) (.disp a' 64 0) [.reg b']) => Nat.beq s' s && Nat.beq a a' && Nat.beq b b' && Nat.beq (AtomOp.alu f).arity 1 | _ => false) &&
    decide (rd (bankAt p) (.disp a 64 0) = some (markAt o two)) && (rd (bankAt p) (.reg b)).isSome) = true := by decide +kernel
theorem marks_way : domOk 3442 [(3443, 5767), (6492, 6502)] = true ∧ domOk 3438 [(3439, 5767), (6492, 6502)] = true ∧ domOk 5178 [(5179, 5187)] = true ∧ predT 5178 = [5171] ∧ (cutOf 5178).isSome = true ∧ headOf 5205 = 5189 ∧ headOf 5183 = 5178 ∧ headOf 5186 = 5178 ∧ headOf 3442 = 3428 := by decide +kernel
theorem line3441 : line 3441 = (some (2744, true), .bra 5767) ∧ look (bankAt 3441) 2744 = some (.binary (.setp .eq 32 false) (.var 27604) (.lit 0)) := by decide +kernel
theorem mark5171 : line 5171 = (some (4596, true), .bra 5178) ∧ look (bankAt 5171) 4596 = some (.binary (.setp .lt 32 false) (.var 27604) (.lit 3)) := by decide +kernel
theorem line5190 : line 5190 = (some (4608, true), .bra 5207) ∧ look (bankAt 5190) 4608 = some (.binary (.setp .gt 32 false) (.var 27604) (.lit 2)) := by decide +kernel
theorem ring_low : ∀ b < 640, AluOp.apply (.sub 32) [b, AluOp.apply (.mulLo 32) [AluOp.apply (.shr 32 false) [AluOp.apply (.mulHi 32 false) [b, 3435973837], 9], 640]] = b := by decide +kernel
theorem mark_adr {B b o : Nat} {two : Bool} (hb : b < 640) (ho : o ≤ 16814848) (hB : B + At.size ≤ 2 ^ 64) {ρ : Valuation} (h1 : ρ 1036 = B) (h2 : markT.eval ρ = b) : (markAt o two).eval ρ = B + (o + (if two then 8 else 4) * b) := by
  have h3 : B + 16900000 < 2 ^ 64 := lt_of_lt_of_le (Nat.add_lt_add_left (by unfold At.size; decide) B) hB
  unfold markAt
  rw [show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval]
  cases two <;> simp only [cond_true, cond_false, Term.eval, h1, h2, op_add, op_wide32, ite_true, Bool.false_eq_true, ite_false] <;> omega
theorem epi_fore8 : ∀ q < tlen, potOk (tab [(0, 286, 0), (1088, 1095, 0), (1102, 1107, 0), (3249, 3256, 0), (3257, 5778, 0), (6492, 6502, 0)]) [(5777, 1)] q = true := tab_ok (by decide +kernel)
theorem epi_role8 : ([5183, 5186, 5205].all fun p => (List.range 16).all fun w => (List.range 2).all fun r => !(roleAt p).testBit (2 * w + r) || Nat.ble 8 w) = true := by decide +kernel
theorem exit_lines8 : ((List.range len).all fun p => match (line p).2 with | .exit => Nat.beq p 6486 || Nat.beq p 6502 | _ => true) = true ∧ roleAt 6502 = 0 := by decide +kernel

namespace World
/-- The task whose tile an epilogue's line marks is one of an expert's, so the tile is some expert's. -/
theorem mark_tile (S : Sums W) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i ∈ [5183, 5186, 5205]) : W.ρ t i 27612 < Arith.off Nr 48 := by
  have T := W.way t
  have hr : 3448 ≤ W.pc t i ∧ W.pc t i < 5767 ∧ 5179 ≤ W.pc t i := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hpc; omega
  obtain ⟨n, a1, a2, a3⟩ := epi_told hi hp (.inl ⟨hr.1, hr.2.1⟩)
  -- its kind is no end
  have hin : ∀ {a}, a ≤ 5179 → within [(a, 5767), (6492, 6502)] (W.st t i).pc = true := fun ha => by
    simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; exact .inl ⟨by change _ ≤ W.pc t i; omega, hr.2.1⟩
  have hl : (W.st t i).pc < tlen := by change W.pc t i < 6503; omega
  obtain ⟨m, hm, hpm, hs⟩ := T.since_dom marks_way.1 hi.le (hin (by decide)) hl
  have hpm : W.pc t m = 3442 := hpm
  have hx := T.passed1 (i := m) (p := 3442) (q := 3441) (r := 2744) (u := 5767) (by omega) hpm (by decide) (by rw [marks_way.2.2.2.2.2.2.2.2]; decide) (by decide) line3441.1 line3441.2 (by decide)
  have k1 : W.ρ t i 27604 = W.ρ t m 27604 := T.hold_ans (K := 3438) (k := 0) (i := m) (by decide) (by decide) hm.le hi.le fun q h3 h4 h5 => by
    rcases Nat.lt_or_eq_of_le h3 with h3 | rfl
    · have := hs q h3 h4.le; rw [h5] at this; exact absurd this (by decide)
    · rw [show (W.st t m).pc = 3442 from hpm] at h5; cases h5
  simp only [Term.eval, op_eq] at hx
  have hx := ite01 hx
  rw [← k1] at hx
  -- and no shared one's
  have h3 : W.ρ t i 27604 % 2 ^ 32 < 3 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpc
    have before : 5179 ≤ W.pc t i ∧ W.pc t i < 5187 → W.ρ t i 27604 % 2 ^ 32 < 3 := fun h => by
      obtain ⟨j, hj, hpj, hsj⟩ := T.since_dom marks_way.2.2.1 hi.le (by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; exact h) hl
      have hpj : W.pc t j = 5178 := hpj
      obtain ⟨j, rfl⟩ := before_head hpj (by decide)
      have hjl : j < (W.runs t).length := by omega
      have hpr := came_from W hjl hpj (by decide) (by decide) marks_way.2.2.2.2.1
      rw [marks_way.2.2.2.1, List.mem_singleton] at hpr
      have hb := (took_br hjl hpr mark5171.1 mark5171.2).1 (by rw [hpj]; decide)
      simp only [Term.eval, op_lt] at hb
      have hb := ite10 hb
      have k2 : W.ρ t i 27604 = W.ρ t j 27604 := T.hold_ans (K := 3438) (k := 0) (i := j) (by decide) (by decide) (by omega) hi.le fun q h3 h4 h5 => by
        rcases Nat.lt_or_ge j q with h6 | h6
        · rcases Nat.lt_or_eq_of_le (show j + 1 ≤ q from h6) with h7 | rfl
          · have := hsj q h7 h4.le; rw [h5] at this; exact absurd this (by decide)
          · rw [show (W.st t (j + 1)).pc = 5178 from hpj] at h5; cases h5
        · obtain rfl : q = j := by omega
          rw [show (W.st t q).pc = 5171 from hpr] at h5; cases h5
      rw [k2]; exact hb
    rcases hpc with h | h | h
    · exact before (by omega)
    · exact before (by omega)
    · have hy := T.passed1 (i := i) (p := 5205) (q := 5190) (r := 4608) (u := 5207) hi.le h (by decide) (by rw [marks_way.2.2.2.2.2.1]; decide) (by decide) line5190.1 line5190.2 (by decide)
      simp only [Term.eval, op_gt] at hy
      have := ite01 hy; omega
  have h32 : W.ρ t i 27604 < 2 ^ 32 := by
    obtain ⟨_, _, -, -, -, -, -, -, T, tm, -, -, h⟩ := a2
    rw [h]; exact Nat.mod_lt _ (by decide)
  obtain ⟨e, h1⟩ := word_all (W := W) a2 (x' := 1) (by decide)
  obtain ⟨q, h2⟩ := word_all (W := W) a2 (x' := 2) (by decide)
  obtain ⟨r, h5⟩ := word_all (W := W) a2 (x' := 5) (by decide)
  obtain ⟨c1, c2, c3, -⟩ := post_words S a2 (by omega) h1 h2 a3 h5
  have h6 : Arith.off Nr (e + 1) = _ := Arith.off_succ _
  have h7 : Arith.off Nr (e + 1) ≤ Arith.off Nr 48 := Arith.off_mono (by omega)
  rw [c3]; unfold blocksTo; omega

/-- **Whoever writes a tile's word before the farewell**: at the tile's place, for a tile of an expert's, and before all that is past the farewell. -/
theorem tile_update (S : Sums W) (O : Opened W) {lo hi p : Nat} (hx : (lo, hi, p) ∈ tileTabs) {e : W.E} {t : Thread k} {i j : Nat} {y : Ev Loc} (he : W.H.ev e = .own t (t, i) j y) (hpc : W.pc t i = p) :
    ∃ s, (s = 4 ∨ s = 8) ∧ ∃ m < Arith.off Nr 48, ∃ op : Op Empty .thread, y = .acc ⟨MegaMoeEightGpus.bytesOf k k.r (lo + s * m) s, op⟩ ∧ hi = lo + s * 640 ∧ W.H.tcgen05 e = false ∧ W.H.proxy e = .generic ∧
      ∀ {e2 : W.E} {u : Thread k} {i2 j2 : Nat} {y2 : Ev Loc}, W.H.ev e2 = .own u (u, i2) j2 y2 → W.Aft u i2 → W.H.tcgen05 e2 = false → W.H.BasePath e e2 := by
  by_cases h776 : p = 776
  · subst h776
    simp only [tileTabs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx
    norm_num at hx
    obtain ⟨rfl, rfl⟩ := hx
    have hA : W.AddAt (W.place t i / 192) e t i := ⟨hpc, rfl, _, _, he⟩
    obtain ⟨-, -, e', he', x, hx', g1, -, u, g2⟩ := tile_add S hA
    obtain ⟨rfl, -, -, -, -, -, -, -⟩ := add_ev S he hpc
    rw [g2] at he
    have hy := (Event.own.inj he).2.2.2
    refine ⟨4, .inl rfl, W.place t i / 192, ?_, _, hy.symm, rfl, by simp [Exec.tcgen05, g2], proxy_own g2 (by simp), fun h1 h2 h3 => adds_over S O g2 h1 hpc h2 h3⟩
    rw [g1, (Arith.spot_is (N := Nr) hx').1]
    have h1 := (Arith.row_in hx').1
    have h2 : Arith.off Nr (e' + 1) = _ := Arith.off_succ _
    have h3 : Arith.off Nr (e' + 1) ≤ Arith.off Nr 48 := Arith.off_mono (by omega)
    omega
  obtain ⟨s, two, a, b, hm, hs, hhi, hlo⟩ : ∃ s two a b, (p, lo, s, two, a, b) ∈ marksL ∧ s = (if two then 8 else 4) ∧ hi = lo + s * 640 ∧ lo ≤ 16814848 ∧ lo % 8 = 0 := by
    simp only [tileTabs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx
    rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact absurd rfl h776
    · exact ⟨4, false, 4606, 4607, by simp [marksL], rfl, by decide, by decide⟩
    · exact ⟨8, true, 4603, 4605, by simp [marksL], rfl, by decide, by decide⟩
    · exact ⟨4, false, 4618, 4619, by simp [marksL], rfl, by decide, by decide⟩
  have hp3 : W.pc t i ∈ [5183, 5186, 5205] := by rw [hpc]; exact (by decide : ∀ x ∈ marksL, x.1 ∈ [5183, 5186, 5205]) _ hm
  have h1 := List.all_eq_true.1 marks_ok _ hm
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  obtain ⟨⟨h1, h2⟩, h3⟩ := h1
  obtain ⟨i', n, rc, e1, hr, hmem⟩ := own_pos he
  cases e1
  have hi := (List.getElem?_eq_some_iff.1 hr).1
  have hp := past_of he
  have N := W.nx hr
  have htile := mark_tile S hi hp hp3
  have h559 := W.off_low (le_refl 48)
  have hrange : 3448 ≤ W.pc t i ∧ W.pc t i < 5767 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp3; omega
  have hbuf := buf_at hi.le hp (by omega) (by unfold tlen; omega)
  have hsz : s ∣ 128 ∧ 0 < s ∧ s ≤ 8 ∧ (s = 4 ∨ s = 8) ∧ s ∣ 8 := by rw [hs]; cases two <;> decide
  have v1 := rd_ok N.win N.lt32 N.on.2 (a := .disp a 64 0) (by rw [show (W.st t i).pc = p from hpc]; exact h2)
  rw [mark_adr (b := W.ρ t i 27612) (by omega) hlo.1 (W.set.buf_low W.set.gpu).1 hbuf (ring_low _ (show W.ρ t i 27612 < 640 by omega)), ← hs] at v1
  obtain ⟨tb, htb⟩ := Option.isSome_iff_exists.1 h3
  have v2 := rd_ok N.win N.lt32 N.on.2 (a := .reg b) (by rw [show (W.st t i).pc = p from hpc]; exact htb)
  have hby := W.set.bytes_buf t (q := k.r) (o := lo + s * W.ρ t i 27612) (w := s) W.set.gpu (by have := Nat.mul_le_mul hsz.2.2.1 (show W.ρ t i 27612 ≤ 640 by omega); unfold At.size; omega) hsz.2.1 hsz.1
    (by rw [Nat.add_mul_mod_self_left]; exact Nat.mod_eq_zero_of_dvd (hsz.2.2.2.2.trans (Nat.dvd_of_mod_eq_zero hlo.2)))
  have key : ∃ op, y = .acc ⟨MegaMoeEightGpus.bytesOf k k.r (lo + s * W.ρ t i 27612) s, op⟩ ∧ (∀ v, op ≠ .nc v) ∧ W.H.tcgen05 e = false := by
    split at h1
    · rename_i wr s' f a' b' hl
      simp only [Bool.and_eq_true, Nat.beq_eq] at h1
      obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, har⟩ := h1
      obtain ⟨u, h4⟩ := N.rec_red1 ((congrArg line hpc).trans hl) har v1 hby v2
      rw [h4] at hmem
      match j, n, hmem with
      | 0, 0, hmem =>
        have hy := by simpa using hmem.symm
        exact ⟨_, hy, by simp, by rw [hy] at he; simp [Exec.tcgen05, he]⟩
      | 0, n + 1, hmem => simp at hmem
      | j + 1, n, hmem => simp at hmem
    · cases h1
  obtain ⟨op, rfl, hnc, htc⟩ := key
  refine ⟨s, hsz.2.2.2.1, W.ρ t i 27612, htile, op, rfl, hhi, htc, proxy_own he (by rintro fp v h; injection h with h; injection h with _ h; exact hnc v h), fun k1 k2 k3 => grid_cross (uses_all W) O.begins he k1 ?_ k2 htc k3⟩
  have hw : 8 ≤ wp t := by
    have g2 := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 epi_role8 (W.pc t i) hp3) (wp t) (List.mem_range.2 (W.wp_lt t))) (rk t) (List.mem_range.2 (rk_lt t))
    rw [role hi hp (by omega)] at g2; simpa [ble_dec] using g2
  have := (W.way t).pot epi_fore8 hi.le (show W.pc t i < 6503 by omega) (a := 0) (by
    change tab _ (W.pc t i) = _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp3
    rcases hp3 with h | h | h <;> rw [h] <;> decide)
  simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this
  unfold Fore
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  exact ⟨by omega, by omega⟩
/-- The last of a byte's writes by the launch. -/
theorem newest_write {l : Loc} (h : ∃ w, W.Mine w ∧ W.H.Writes w ∧ W.H.In w l) : ∃ z, (W.Mine z ∧ W.H.Writes z ∧ W.H.In z l) ∧ ∀ w, W.Mine w → W.H.Writes w → W.H.In w l → w = z ∨ W.H.co w z := by
  classical
  let A := W.X.fin.toFinset.filter fun w => W.Mine w ∧ W.H.Writes w ∧ W.H.In w l
  have mem : ∀ {w}, w ∈ A ↔ W.Mine w ∧ W.H.Writes w ∧ W.H.In w l := fun {w} => by
    simp only [A, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨fun h => h.2, fun h => ⟨(mine_iff.1 h.1).not_init, h⟩⟩
  have hne : A.Nonempty := by obtain ⟨w, h⟩ := h; exact ⟨w, mem.2 h⟩
  obtain ⟨z, hz, hmax⟩ := Finset.exists_max_image A (fun c => (A.filter (W.H.co · c)).card) hne
  refine ⟨z, mem.1 hz, fun w h1 h2 h3 => or_iff_not_imp_left.2 fun hwz => ?_⟩
  obtain ⟨z1, z2, z3⟩ := mem.1 hz
  have hw := mem.2 ⟨h1, h2, h3⟩
  refine (W.ha.wf.co_total w z h2 z2 ⟨l, h3, z3⟩ hwz).resolve_right fun q => ?_
  refine absurd (hmax w hw) (Nat.not_le.2 (Finset.card_lt_card ⟨fun a ha => ?_, fun sub => ?_⟩))
  · obtain ⟨haA, hac⟩ := Finset.mem_filter.1 ha
    exact Finset.mem_filter.2 ⟨haA, W.ha.wf.co_trans _ _ _ hac q ⟨l, (mem.1 haA).2.2, h3⟩⟩
  · exact W.ha.wf.co_irrefl z (Finset.mem_filter.1 (sub (Finset.mem_filter.2 ⟨hz, q⟩))).2
theorem exit_pc {e : W.E} {t : Thread k} {n q : Nat} (hz : W.H.ev e = .own t (t, n) q .exit) : W.pc t n = 6486 := by
  obtain ⟨n', m, rc, h1, h2, h3⟩ := own_pos hz
  cases h1
  have hi := (List.getElem?_eq_some_iff.1 h2).1
  have hv := valid_of_ev hz (by simp) h2
  obtain ⟨st, h4, h5⟩ := Option.bind_eq_some_iff.1 h3
  have hc := (W.nx h2).fetch
  have h6 : (line (W.pc t n)).2 = .exit := by
    unfold Valid at hv
    rw [hc] at hv
    obtain ⟨_, _, v⟩ := hv
    by_contra he
    have := step_common (fun a mb cm e => W.X.no_cancel t (line (W.pc t n)).1 a mb cm (e ▸ List.mem_of_getElem? hc)) he v st (List.mem_of_getElem? h4) _ (List.mem_of_getElem? h5)
    simp at this
  have h7 := List.all_eq_true.1 exit_lines8.1 (W.pc t n) (List.mem_range.2 ((W.way t).pc_lt hi))
  rw [h6] at h7
  simp only [Bool.or_eq_true, Nat.beq_eq] at h7
  refine h7.resolve_right fun h8 => ?_
  have := (fit hi.le (past_of hz) (by omega)).2
  rw [h8, exit_lines8.2, Nat.zero_testBit] at this; cases this
/-- **When the kernel has ended, the words of a tile are 0**, or nobody of its threads has written there. -/
theorem tiles_zeroed (S : Sums W) (O : Opened W) (over : Over W) {lo hi p o : Nat} (hx : (lo, hi, p) ∈ tileTabs) (h : lo ≤ o ∧ o < hi) : Zeroed W o := by
  by_cases hw : ∃ w, W.Mine w ∧ W.H.Writes w ∧ W.H.In w (buf k o)
  swap
  · exact .inl fun w h1 h2 h3 => hw ⟨w, h1, h2, h3⟩
  right
  -- some clearing of the byte is there
  have hclr : ∃ z : W.E, ∃ (t : Thread k) (i : Nat) (a : List Loc), W.H.ev z = .own t (t, i) 0 (.acc ⟨a, .write .weak 0⟩) ∧ W.pc t i ∈ clears.map (·.1) ∧ W.H.In z (buf k o) := by
    obtain ⟨w, h1, h2, h3⟩ := hw
    obtain ⟨t, i, j, a, L, hpc⟩ := tile_writer h1 h2 hx h h3
    rcases hpc with hpc | hpc
    swap
    · obtain ⟨-, -, v, c, o', two, hc⟩ := clear_in hpc
      obtain ⟨rfl, h4⟩ := clear_ev L.ev hc
      exact ⟨w, t, i, _, h4 ▸ L.ev, hpc, h3⟩
    obtain ⟨s, hs, m, hm, op, h4, hhi, -⟩ := tile_update S O hx L.ev hpc
    have hev := L.ev
    rw [h4] at hev
    have h5 : W.H.fp w = _ := fp_word W.set.gpu hev
    have h6 : _ ∈ W.H.fp w := h3
    rw [h5] at h6
    obtain ⟨b, hb, e'⟩ := mem_word.1 h6
    have e' := (Front.Loc.heap.inj (Prod.mk.inj e').2).2
    -- its expert's block has cleared it
    obtain ⟨e, he, x, hx', rfl⟩ := Arith.block_of hm
    have h512 : x < 512 := by have := W.rows_le he; unfold Arith.blk at hx'; omega
    obtain ⟨u, u1, u2, u3⟩ := W.thread (e + 1) (x % 128 / 32) (x % 128 % 32) (by omega) (by omega) (by omega)
    obtain ⟨ex, n, q, hex⟩ := over u
    have hex : W.H.ev ex = .own u (u, n) q .exit := hex
    have hend := exit_pc hex
    have hn : n < (W.runs u).length := ev_len hex
    obtain ⟨d, two, hd, h8⟩ : ∃ d two, (d, lo, two) ∈ [(0, 37632, false), (1, 4231936, false), (3, 8426240, true), (4, 16814848, false)] ∧ (if two then 8 else 4) = s := by
      simp only [tileTabs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx
      rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact ⟨0, false, by simp, by simp only [Bool.false_eq_true, ite_false]; omega⟩
      · exact ⟨1, false, by simp, by simp only [Bool.false_eq_true, ite_false]; omega⟩
      · exact ⟨3, true, by simp, by simp only [ite_true]; omega⟩
      · exact ⟨4, false, by simp, by simp only [Bool.false_eq_true, ite_false]; omega⟩
    obtain ⟨i1, k1, v, c, k2, k3⟩ := cleared_at S hn (past_of hex) hend (by omega) he u1 hx' (by unfold wp at u2; unfold ln at u3; omega) hd
    have hne : i1 ≠ n := by rintro rfl; have := (clear_in (List.mem_map.2 ⟨_, k2, rfl⟩)).2.1; omega
    have k4 := clear_rec (by omega) ((past_of hex).mono k1) k2
    rw [k3, h8] at k4
    obtain ⟨z, hz⟩ := there (i := i1) (by omega) (past_of hex i1 (by omega)) k4
    refine ⟨z, u, i1, _, hz, List.mem_map.2 ⟨_, k2, rfl⟩, ?_⟩
    show _ ∈ W.H.fp z
    rw [fp_word W.set.gpu hz]
    exact mem_word.2 ⟨b, hb, by rw [← e']; rfl⟩
  obtain ⟨z0, t0, i0, a0, c1, c2, c3⟩ := hclr
  obtain ⟨z, ⟨z1, z2, z3⟩, hz⟩ := newest_write hw
  -- the last write is a clearing
  obtain ⟨t, i, j, a, L, hpc⟩ := tile_writer z1 z2 hx h z3
  have hcl : W.pc t i ∈ clears.map (·.1) := by
    refine hpc.resolve_left fun hpc => ?_
    obtain ⟨s, hs, m, hm, op, h4, hhi, h5, h6, h7⟩ := tile_update S O hx L.ev hpc
    have t0c : W.H.tcgen05 z0 = false := by simp [Exec.tcgen05, c1]
    have hne : z ≠ z0 := by
      rintro rfl
      have := L.ev; rw [c1] at this
      injection this with q1 q2; cases q2
      have h9 := (clear_in c2).2.1
      have h10 := (by decide : ∀ x ∈ tileTabs, x.2.2 = 776 ∨ 5183 ≤ x.2.2) _ hx
      rcases h10 with h10 | h10
      · have := (clear_in c2).1; simp only at h10; omega
      · simp only at h10; omega
    have hev := L.ev
    rw [h4] at hev
    have hb := h7 c1 (aft_clear (ev_len c1) (past_of c1) ⟨(clear_in c2).1, (clear_in c2).2.1⟩) t0c
    obtain ⟨-, -, v, c, o', two, hc⟩ := clear_in c2
    have c4 := (clear_ev c1 hc).2
    have c5 : W.H.ev z0 = .own t0 (t0, i0) 0 (.acc ⟨MegaMoeEightGpus.bytesOf k k.r (o' + (if two then 8 else 4) * (W.ρ t0 i0 v % 2 ^ 32 % 640)) (if two then 8 else 4), .write .weak 0⟩) := by rw [← c4]; exact c1
    have f1 : W.H.fp z = _ := fp_word W.set.gpu hev
    have f2 : W.H.fp z0 = _ := fp_word W.set.gpu c5
    -- both are one word
    have g1 : _ ∈ W.H.fp z := z3
    have g2 : _ ∈ W.H.fp z0 := c3
    rw [f1] at g1; rw [f2] at g2
    obtain ⟨b1, hb1, e1⟩ := mem_word.1 g1
    obtain ⟨b2, hb2, e2⟩ := mem_word.1 g2
    have e1 := (Front.Loc.heap.inj (Prod.mk.inj e1).2).2
    have e2 := (Front.Loc.heap.inj (Prod.mk.inj e2).2).2
    have hm' := Nat.mod_lt (W.ρ t0 i0 v % 2 ^ 32) (show 0 < 640 by decide)
    have same : lo + s * m = o' + (if two then 8 else 4) * (W.ρ t0 i0 v % 2 ^ 32 % 640) ∧ s = (if two then 8 else 4) := by
      have q1 := (by decide : ∀ x ∈ clears, (x.2.2.2.1, x.2.2.2.2) ∈ [(37632, false), (4231936, false), (8426240, true), (16814848, false)]) _ hc
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at q1
      simp only [tileTabs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx
      have := W.off_low (le_refl 48)
      rcases q1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [ite_true, Bool.false_eq_true, ite_false] at e2 hb2 ⊢ <;>
        rcases hx with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> rcases hs with rfl | rfl <;> omega
    have hsz : 0 < s := by omega
    have hC : W.H.Cause z z0 := W.ha.base_cause hb h6 (proxy_own c1 (by simp)) (by
      have lo8 : k.r < 8 := W.set.gpu
      rw [W.X.address_word lo8 lo8 hsz W.set.number hev f1, W.X.address_word lo8 lo8 hsz W.set.number c5 (f2.trans (by rw [← same.1, ← same.2]))])
    have wz0 : W.H.Writes z0 := by simp [Exec.Writes, Exec.acc?, c1, Op.writes]
    have q1 := co_of hC z2 wz0 z3 c3 hne
    rcases hz z0 ⟨t0, by simp [Exec.thOf, c1]⟩ wz0 c3 with q2 | q2
    · exact hne q2.symm
    · exact W.ha.wf.co_irrefl z (W.ha.wf.co_trans _ _ _ q1 q2 ⟨_, z3, z3⟩)
  obtain ⟨-, -, v, c, o', two, hc⟩ := clear_in hcl
  obtain ⟨rfl, h4⟩ := clear_ev L.ev hc
  have hev := L.ev
  rw [h4] at hev
  intro b hb
  obtain rfl : b = 0 := by omega
  refine ⟨z, z1, ⟨z2, z3, fun i _ => ?_⟩, hz⟩
  simp only [Exec.wv, hev, Exec.acc?, Op.mapR]
  simp [Val.part, bits]
end World
end Lachesis.MegaMoeEightGpus
