import Kernels.MegaMoe.LackS7
import Kernels.MegaMoe.PoolR

/-! # No second task has counted where a first is still to be written -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv Epi

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

/-- The word that says how often block `v`'s second products are done with. -/
def secondT (v : Nat) : Term := .disp (.binary (.add 64) (.binary (.add 64) (.var 1036) (.binary (.mulWide 32 false) (restT v) (.lit 4))) (.lit 16814848)) 64 0
theorem line2965 : line 2965 = (none, .spin (.strong .acquire .gpu) (.sp .global) 4 2325 (.disp 2322 64 0) [(.setp .ne 32 false, 2326, [.reg 2325, .reg 2324])] 2326 true) ∧ ((rd (bankAt 2965) (.disp 2322 64 0)).any fun t => sameT (strip t) (secondT 23468)) = true ∧
    rd (bankAt 2965) (.reg 2324) = some (.binary (.and 32) (.binary (.shr 32 false) (.binary (.mulHi 32 false) (.var 23468) (.lit 3123612579)) (.lit 2)) (.lit 1073741808)) := by decide +kernel
theorem line4938 : line 4938 = (none, .red (.strong (.relaxed, .relaxed) .gpu) (.sp .global) 4 1 (.alu (.add 32)) (.disp 4435 64 0) [.reg 4436]) ∧ ((rd (bankAt 4938) (.disp 4435 64 0)).any fun t => sameT (strip t) (secondT 23468)) = true ∧
    line 2923 = (some (2288, true), .bra 5395) ∧ look (bankAt 2923) 2288 = some (.binary (.setp .eq 32 false) (.var 23460) (.lit 0)) ∧ headOf 2959 ≤ 2920 ∧ domOk 4924 [(4925, 4947)] = true := by decide +kernel
theorem done_at {B x : Nat} (hB : B + 371311872 ≤ 2 ^ 64) (hx : x < 88) : (((B + x % 2 ^ 32 * (4 % 2 ^ 32)) % 2 ^ 64 + 16814848) % 2 ^ 64 + 0) % 2 ^ 64 = B + 16814848 + 4 * x := by omega
theorem done_eval {ρ : Valuation} {v B : Nat} (h1 : ρ 1036 = B) (hB : B + 371311872 ≤ 2 ^ 64) (hv : ρ v ≤ 87) : (secondT v).eval ρ = B + 16814848 + 4 * ρ v := by
  rw [secondT, show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval]
  simp only [Term.eval, op_wide32, op_add, h1, rest_eval (show ρ v < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show ρ v < 88 by omega)]
  exact done_at hB (by omega)
/-- What the wait at line 2965 asks for. -/
def zeroAsk : Term := .binary (.and 32) (.binary (.shr 32 false) (.binary (.mulHi 32 false) (.var 23468) (.lit 3123612579)) (.lit 2)) (.lit 1073741808)
theorem ask_num : ∀ b < 88, ((b % 2 ^ 32 * (3123612579 % 2 ^ 32) / 2 ^ 32) % 2 ^ 32 / 2 ^ 2 &&& 1073741808) % 2 ^ 32 = 0 := by decide +kernel
theorem ask_eval {ρ : Valuation} (h : ρ 23468 ≤ 87) : zeroAsk.eval ρ = 0 := by
  simp only [zeroAsk, Term.eval, op_and, op_hi, op_shr _ _ _ (show 2 ≤ 32 by decide) (show 2 < 2 ^ 32 by decide)]
  exact ask_num _ (by omega)

/-- What stands alone in a record. -/
theorem lone_acc {o : List (List (Ev Loc))} {a x : Access Loc Empty .thread} {j n : Nat} (h : o = [[.acc a]]) (h' : (o[j]?).bind (·[n]?) = some (.acc x)) : x = a := by
  subst h
  match j, n, h' with
  | 0, 0, h' => simpa using h'.symm
  | 0, n + 1, h' => simp at h'
  | j + 1, _, h' => simp at h'

namespace World
/-- Who halts at a word to which nothing was written is not answered by zero. -/
theorem Halts.zero (S : W.Stopped) {t : Thread k} {i j o w : Nat} {sm : Strength Rd} {c : Cond} {v : Val} (h : W.Halts t i j ⟨gl k (bufA k + o) w, .read sm (.wait c) v⟩) (h1 : 32 ≤ o) (h2 : o + w ≤ 155357952) (h0 : ∀ w' l, l ∈ gl k (bufA k + o) w → W.H.Writes w' → W.H.In w' l → W.H.IsInit w') : c.eval (.num 0) ≠ some true := by
  obtain ⟨g1, g2⟩ := gl_at W (v := bufA k + o) (w := w) (by omega) (by omega)
  have bits : ∀ l ∈ gl k (bufA k + o) w, (W.H.space l).bits = 8 := fun l hl => bits_gl (by omega) (by omega) hl
  -- the host's zero
  have zero : ∀ w' l, l ∈ gl k (bufA k + o) w → W.LastW w' l → W.H.fp w' = [l] ∧ ∃ x, W.H.wv w' = .num x ∧ x % 256 = 0 := fun w' l hl hw => by
    obtain ⟨l', z, hz⟩ := h0 w' l hl hw.1 hw.2.1
    obtain rfl : l' = l := by have := hw.2.1; simpa [Exec.In, Exec.fp, hz, eq_comm] using this
    obtain ⟨j2, h3, h4⟩ := mem_gl hl
    have this : (k.prog d).init l' = _ := KLaunch.Holds.init W.set.admits (W.set.host.words.2 (o + j2) (by omega) (by omega)) (j := 0) (l := l') (by decide) (by
      rw [show inBuffer k (o + j2) + 0 = bufA k + o + j2 by unfold inBuffer; change bufA k + _ + 0 = _; omega]; exact h4)
    rw [← W.he.initial_value hz] at this
    subst this
    exact ⟨by simp only [Exec.fp, hz], _, by simp only [Exec.wv, hz, Exec.acc?]; rfl, by simp⟩
  obtain ⟨v', h3, h4⟩ := h.fails
  intro hc
  rcases h3 with ⟨ho, w', l, ⟨h5, h6⟩, rfl⟩ | ⟨⟨n', rfl, h5⟩, h6⟩
  · obtain ⟨-, x, h7, -⟩ := zero w' l h5 h6
    rw [h7] at ho; cases ho
  · have hsum : ∀ fp : List Loc, (∀ l ∈ fp, (W.H.space l).bits = 8) → (fp.map fun l => (W.H.space l).bits).sum = 8 * fp.length := fun fp => by
      induction fp with
      | nil => intro _; rfl
      | cons x xs ih => intro hx; rw [List.map_cons, List.sum_cons, hx x (List.mem_cons_self ..), ih fun l hl => hx l (List.mem_cons_of_mem _ hl), List.length_cons]; ring
    rw [hsum _ bits, pow_mul] at h5
    have key : ∀ i < (gl k (bufA k + o) w).length, n' / 256 ^ i % 256 = 0 := fun i hi => by
      have hm := List.getElem?_eq_getElem hi
      have hmem := List.getElem_mem hi
      obtain ⟨w', hw'⟩ := S.last_ (gl k (bufA k + o) w)[i]
      obtain ⟨h7, x, h8, h9⟩ := zero w' _ hmem hw'
      have := (h6 w' _ ⟨hmem, hw'⟩).2 i 0 _ hm (by rw [h7]; rfl) (by rw [h8, bits _ hmem]; rfl)
      rw [bits _ hmem] at this
      have := Option.some.inj this
      rw [bits8, bits8] at this
      rw [this, pow_zero, Nat.div_one, h9]
    have e : n' = 0 := Nat.le_zero.1 (byte_le h5 fun i hi => .inr (by rw [key i hi]; simp))
    rw [e] at h4
    simp only [Op.withVal, Op.answers, hc] at h4
    revert h4; decide

/-- **Between lines 2960 and 4924 a lane's task is of the first matrix.** -/
theorem kind_one {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : 2960 ≤ W.pc t i ∧ W.pc t i < 4923) : W.ρ t i 23460 = 1 := by
  obtain ⟨_, _, _, -, h2, -⟩ := epi_task hi hp (.inl (by omega))
  obtain ⟨m, g1, g2, g3⟩ := (W.way t).since_dom epi_doms.2.2.2 hi.le (show within _ (W.pc t i) = true by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; omega) ((W.way t).pc_lt hi)
  have g2 : W.pc t m = 2959 := g2
  have g4 := g3 (m + 1) (by omega) (by omega)
  have hc := (took_br (by omega) g2 kind_split.1 kind_split.2).2 fun h => by rw [show (W.st t (m + 1)).pc = 4924 from h] at g4; revert g4; decide
  have e1 : W.ρ t i 23460 = W.ρ t m 23460 := (W.way t).hold_ans (K := 2920) (k := 0) (by decide) (by decide) g1.le hi.le fun q h1 h2 h3 => by
    rcases Nat.lt_or_eq_of_le h1 with h1 | h1
    · have := g3 q h1 h2.le; rw [h3] at this; revert this; decide
    · subst h1; rw [show (W.st t m).pc = 2959 from g2] at h3; cases h3
  have h2' : W.ρ t i 23460 ≤ 2 := (word_low (told_all_right W) h2).1 rfl
  rw [e1] at h2' ⊢
  simp only [Term.eval, op_and, op_ne] at hc
  generalize W.ρ t m 23460 = z at *
  interval_cases z
  · exact absurd hc (by decide)
  · rfl
  · exact absurd hc (by decide)
/-- **And at line 4938 of the second.** -/
theorem kind_two {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : W.pc t i = 4938) : W.ρ t i 23460 = 2 := by
  have T := W.way t
  obtain ⟨-, -, l1, l2, l3, l4⟩ := line4938
  obtain ⟨-, -, -, -, -, p6, p7, -⟩ := round_text
  obtain ⟨_, _, _, -, h2, -⟩ := epi_task hi hp (.inr (by omega))
  obtain ⟨m, g1, g2, g3⟩ := T.since_dom l4 hi.le (show within _ (W.pc t i) = true by rw [h]; decide) (T.pc_lt hi)
  have g2 : W.pc t m = 4924 := g2
  obtain ⟨y, rfl⟩ : ∃ y, m = y + 1 := by
    cases m with
    | zero => exact absurd (T.pc0.symm.trans g2) (by decide)
    | succ y => exact ⟨y, rfl⟩
  have hyl : y < (W.runs t).length := by omega
  have hpr := came_from W hyl g2 (by decide) p7
  rw [p6, List.mem_singleton] at hpr
  have h9 := (took_br hyl hpr kind_split.1 kind_split.2).1 (by rw [g2]; decide)
  have h8 := T.passed1 (i := y) (p := 2959) (q := 2923) (r := 2288) (u := 5395) hyl.le hpr (by decide) (l3.trans (by decide)) (by decide) l1 l2 (by decide)
  have e1 : W.ρ t i 23460 = W.ρ t y 23460 := T.hold_ans (K := 2920) (k := 0) (by decide) (by decide) (by omega) hi.le fun q h1 h2 h3 => by
    rcases Nat.lt_or_eq_of_le h1 with h1 | h1
    · rcases Nat.lt_or_eq_of_le (show y + 1 ≤ q from h1) with h4 | h4
      · have := g3 q h4 h2.le; rw [h3] at this; revert this; decide
      · rw [← h4, show (W.st t (y + 1)).pc = 4924 from g2] at h3; cases h3
    · subst h1; rw [show (W.st t y).pc = 2959 from hpr] at h3; cases h3
  have h2' : W.ρ t i 23460 ≤ 2 := (word_low (told_all_right W) h2).1 rfl
  rw [e1] at h2' ⊢
  simp only [Term.eval, op_and, op_ne, op_eq] at h9 h8
  generalize W.ρ t y 23460 = z at *
  interval_cases z
  · exact absurd h8 (by decide)
  · exact absurd (by decide) h9
  · rfl

/-- **A second task that counts has a loader that has heard both marks of each slice of its block.** -/
theorem all_marked {t : Thread k} {i j n b s : Nat} {e : W.E} {y : Ev Loc} (he : W.H.ev e = .own t (t, i) j y) (c : W.H.tcgen05 e = false) (hw : 8 ≤ wp t) (hr : 2941 ≤ W.pc t i ∧ W.pc t i < 5395) (hn : rnd W t i = n + 1) (hj : Job W t.1 n 2 b s) {s1 r : Nat} (hs : s1 < 16) (hr2 : r < 2) :
    ∃ (c' n' : Nat) (u : Thread k) (iu : Nat), Job W c' n' 1 b s1 ∧ ld u.1 = ld c' ∧ rk u = r ∧ wp u = 8 ∧ rnd W u iu = n' + 1 ∧ W.pc u iu = 4918 ∧ iu < (W.runs u).length ∧ W.Past u iu := by
  have TN := told_all_right W
  obtain ⟨v, iv, a', g1, g2, g3, g4, ⟨j', y', h1⟩, ha', g5⟩ := products_heard he c hw hr hn
  have hiv := ev_lt h1
  have hpv := past_of h1
  have V := W.way v
  have hstp : stp W v iv = 16 * rnd W v iv := step_out hiv hpv (by rw [g2]; decide)
  obtain ⟨jq, q, o, sc, z, k1, k2, k3, -, k4, -⟩ := stage_there TN (by omega) h1 (n := 16 * n + s1) (by omega)
  have hjl : jq < (W.runs v).length := by omega
  have k2 : W.pc v jq = 1500 := by
    rw [g3] at k2
    have k2 : W.pc v jq ∈ [1500, 5879, 5889, 5899, 5909, 5919] := k2
    have h5 := V.pot late_none5 hiv.le (V.pc_lt hiv) (a := 0) (by rw [show (W.st v iv).pc = 1547 from g2]; decide)
    simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h5
    have key : ∀ K, W.pc v jq = K → 0 < cnt (W.st v) K iv := fun K hK => by
      have h6 := V.cnt_mono (K := K) (show jq + 1 ≤ iv from k1)
      have h7 : cnt (W.st v) K (jq + 1) = cnt (W.st v) K jq + 1 := by simp only [cnt]; rw [ite_eq_left hK]
      omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at k2
    rcases k2 with h | h | h | h | h | h
    · exact h
    all_goals (have := key _ h; omega)
  obtain ⟨n', m1, m2, m3, -⟩ := step_in (a := 1472) (b := 1501) (v := 123809) (x := 0) hjl (hpv.mono k1.le) (by decide) (by omega) (by omega)
  have m4 := step_low hjl (hpv.mono k1.le) (by omega)
  obtain ⟨rfl, m5⟩ : n' = n ∧ W.ρ v jq 123809 = s1 := by omega
  obtain ⟨c', n'', w, iw, ju, x, yx, p1, p2, p3, p4, p5, p6, p7, p8⟩ := slice_heard k4 (by simp [Exec.tcgen05, k4]) (by omega) m1 (by rw [g1]; exact hj) (r := r) hr2
  exact ⟨c', n'', w, iw, by rw [← m5]; exact p1, p2, p3, p4, p5, p6, ev_lt p7, past_of p7⟩

/-- The address of a block's word, as a lane has it. -/
theorem second_at {v : Thread k} {m R : Nat} (hm : m < (W.runs v).length) (hpm : W.Past v m) (hA : ((rd (bankAt (W.pc v m)) (.disp R 64 0)).any fun t => sameT (strip t) (secondT 23468)) = true) (h1 : 118 ≤ W.pc v m) (h2 : W.ρ v m 23468 ≤ 87) :
    (W.st v m).val (env k d v) (.disp R 64 0) = some (bufA k + 16814848 + 4 * W.ρ v m 23468) := by
  have Nx := W.nx (List.getElem?_eq_getElem hm)
  obtain ⟨tm, h5, h6⟩ := (Option.any_eq_true _ _).1 hA
  rw [rd_ok Nx.win Nx.lt32 Nx.on.2 (a := .disp R 64 0) h5, ← strip_eval, sameT_eq h6, done_eval (buf hm.le hpm h1 Nx.lt) (buf_room W).2.1 h2]

/-- What line 4938 does. -/
theorem second_red {v : Thread k} {m j' : Nat} {w : W.E} {x : Access Loc Empty .thread} (g1 : W.H.ev w = .own v (v, m) j' (.acc x)) (hp4 : W.pc v m = 4938) (hb2 : W.ρ v m 23468 ≤ 87) : x.fp = gl k (bufA k + 16814848 + 4 * W.ρ v m 23468) 4 ∧ W.H.tcgen05 w = false := by
  obtain ⟨-, h64, h16⟩ := buf_room W
  obtain ⟨_, n0, rc, e1, g2, e3⟩ := own_pos g1
  cases e1
  have hm := (List.getElem?_eq_some_iff.1 g2).1
  have hvb := second_at hm (past_of g1) (R := 4435) (by rw [hp4]; exact line4938.2.1) (by omega) hb2
  obtain ⟨u0, y0, -, k2⟩ := one_red' W g2 (valid_of_ev g1 (by simp) g2) ((congrArg line hp4).trans line4938.1) hvb (by omega) (by omega) (by omega) (by decide)
  obtain rfl := lone_acc k2 e3
  exact ⟨rfl, by simp [Exec.tcgen05, g1]⟩
/-- A byte is of one block's word. -/
theorem same_block {b r : Nat} {l : Loc} (hl : l ∈ gl k (bufA k + (16814848 + 4 * b)) 4) (hr : l ∈ gl k (bufA k + 16814848 + 4 * r) 4) : r = b := by
  obtain ⟨j2, h1, h2⟩ := mem_gl hl
  obtain ⟨j3, h3, h4⟩ := mem_gl hr
  have := KLaunch.allocLoc_inj h2 h4; omega

/-- **Whoever writes to a block's word is, before the farewell, in a second task of the block.** -/
theorem second_who (early : ∀ {e : W.E} {u : Thread k} {i2 j2 : Nat} {y : Ev Loc}, W.H.ev e = .own u (u, i2) j2 y → ¬Aft W u i2) {b : Nat} (hb : b ≤ 87) {w : W.E} {l : Loc} (hl : l ∈ gl k (bufA k + (16814848 + 4 * b)) 4) (hw : W.H.Writes w) (hwl : W.H.In w l) (hi : ¬W.H.IsInit w) :
    ∃ (v : Thread k) (m j : Nat) (x : Access Loc Empty .thread) (n s : Nat), W.H.ev w = .own v (v, m) j (.acc x) ∧ W.H.tcgen05 w = false ∧ W.pc v m = 4938 ∧ 8 ≤ wp v ∧ rnd W v m = n + 1 ∧ Job W v.1 n 2 b s := by
  have TN := told_all_right W
  obtain ⟨-, h64, h16⟩ := buf_room W
  obtain ⟨j2, h1, h2⟩ := mem_gl hl
  rw [Nat.add_assoc] at h2
  obtain ⟨v, m, j', x, rc, g1, g2, g3, g4, g5, g6 | ⟨y, g6, g7, g8, g9⟩ | ⟨-, g6, -⟩⟩ := writer hwl hi hw h2 (by omega)
  · exact absurd g6.2 (early g1)
  · have hp4 : W.pc v m = 4938 := by
      have := (by decide : ∀ x ∈ putL, x.2.2 ≤ 16814848 ∨ 16815200 ≤ x.2.1 ∨ x.1 = 4938) y g6
      omega
    have hm := (List.getElem?_eq_some_iff.1 g2).1
    obtain ⟨n2, u2, iu2, b1, b2, b3, b4⟩ := epi_task hm g4 (.inr (by omega))
    rw [kind_two hm g4 hp4] at b2
    have hb2 := (word_low TN b3).2.2 rfl
    have hsame : W.ρ v m 23468 = b := same_block hl (by rw [← (second_red g1 hp4 hb2).1]; simpa only [Exec.In, Exec.fp, g1, Ev.fp] using hwl)
    rw [hsame] at b3
    exact ⟨v, m, j', _, n2, _, g1, (second_red g1 hp4 hb2).2, hp4, epi_warp hm g4 (by omega), b1, ⟨u2, iu2, b2⟩, ⟨u2, iu2, b3⟩, ⟨u2, iu2, b4⟩⟩
  · omega

/-- **Who halts at line 2965 has no mark of its round in its block**: that mark lies behind a barrier to which it has not come. -/
theorem no_mark_yet {t z : Thread k} {i j iz n : Nat} {a : Access Loc Empty .thread} (h : W.Halts t i j a) (hpc : W.pc t i = 2965) (hw : 8 ≤ wp t) (hn : cnt (W.st t) 2918 i = n + 1) (hz : z.1.val = t.1.val) (hwz : wp z = 8) (hi : iz < (W.runs z).length) (hp : W.Past z iz) (hpz : W.pc z iz = 4918) (hnz : cnt (W.st z) 2918 iz = n + 1) : False := by
  have hw16 := W.wp_lt t
  have hT := task_no h.lt.le (.inl (by change 2919 ≤ W.pc t i ∧ W.pc t i < 4904; omega))
  have p1 := (W.way z).pot tasksT hi.le (a := 0) ((W.way z).pc_lt hi) (by rw [show (W.st z iz).pc = 4918 from hpz]; decide)
  simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at p1
  have p2 : cntL [4903, 5393, 5406, 5419] (W.st z) iz = n + 1 := by
    rw [cntL_cons (by decide), cntL_cons (by decide), cntL_cons (by decide), cntL_cons (by decide), cntL_nil]; omega
  have p3 : n < cntL (barLs (2 : Fin 16)) (W.st z) iz := by
    have : cntL (barLs (2 : Fin 16)) (W.st z) iz = n + 1 := p2
    omega
  obtain ⟨_, -, _, _, _, q', -, -, -, -, d3⟩ := bar_past (b := 2) (n := n) hi.le hp (late_two ⟨by omega, by omega⟩) p3
  obtain ⟨iv, _, a5, l1, l2, l3, l4, l5, -, -⟩ := bar_heard d3 (Nat.lt_succ_self _) (u := t) hz.symm (late_two ⟨hw, hw16⟩)
  have l3 : W.pc t iv ∈ barLs 2 := l3
  have l4 : cntL (barLs 2) (W.st t) iv = n := l4
  have l6 : iv < i := by
    rcases h.last l5 with h | ⟨rfl, -⟩
    · exact h
    · rw [hpc] at l3; exact absurd l3 (by decide)
  have := cntL_mono (L := barLs 2) (st := W.st t) (show iv + 1 ≤ i from l6)
  rw [cntL_step, l4, ite_eq_left (show (W.st t iv).pc ∈ barLs 2 from l3)] at this
  omega

/-- The wait at line 2965 is for zero. -/
theorem asks_zero {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 2965) (hb : W.ρ t i 23468 ≤ 87) : ∃ N, (W.st t i).regs 2324 = some N ∧ AluOp.apply (.setp .ne 32 false) [0, N] = 0 := by
  have Nx := W.nx (List.getElem?_eq_getElem hi)
  have v2 := rd_ok Nx.win Nx.lt32 Nx.on.2 (a := .reg 2324) (by rw [show (W.st t i).pc = 2965 from hpc]; exact line2965.2.2)
  exact ⟨0, v2.trans (congrArg some (ask_eval hb)), by decide⟩
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.all_marked
#print axioms Lachesis.MegaMoe.World.second_who
#print axioms Lachesis.MegaMoe.World.no_mark_yet
