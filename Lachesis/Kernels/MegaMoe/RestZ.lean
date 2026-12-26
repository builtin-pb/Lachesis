import Kernels.MegaMoe.RestR
import Kernels.MegaMoe.Slices2
import Kernels.MegaMoe.ToldP

/-! # A run that ends leaves zeros behind the buffer's first words -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {t u : Thread k} {i j : Nat} {N : Nat → Nat}

/-- Block `b` is one of an expert's. -/
def OfExpert (N : Nat → Nat) (b : Nat) : Prop := ∃ e < 16, ∃ q < blk (N e), b = sumTo N e + q

theorem seat_of_expert (hN : ∀ e < 16, N e ≤ 17280) {P p f : Nat} (h : Seat N P p f) : OfExpert N (p / 240) := by
  obtain ⟨e, h15, b1, b2, b3, -⟩ := h
  have hNe := hN e (by omega)
  have b4 := cum_succ N h15
  have b5 := quo_blk (n := N e) (x := P - cum N e) (by omega) hNe
  obtain ⟨g1, g2, -⟩ := per_facts (n := N e) (by omega) hNe
  have b6 := Nat.mod_lt (P - cum N e) (show 0 < per (N e) by omega)
  exact ⟨e, by omega, _, b5, by rw [b3, (div240 (b6.trans_le g2)).1]⟩

/-- The lines that add to a block of rows' words, with their operand, the word's place and size. -/
def epiL : List (Nat × Src Nat × Nat × Bool) := [(4918, .disp 4421 64 0, 8426240, true), (4921, .disp 4424 64 0, 4231936, false), (4938, .disp 4435 64 0, 16814848, false)]
/-- The address of the word of a task's block in the table that begins at byte `o`. -/
def epiT (o : Nat) : Bool → Term
  | true => wordT 23468
  | false => .disp (.binary (.add 64) (.binary (.add 64) (.var 1036) (.binary (.mulWide 32 false) (restT 23468) (.lit 4))) (.lit o)) 64 0
theorem epi_lines : ∀ x ∈ epiL, gtaps (line x.1).2 = [(x.2.1, if x.2.2.2 then 8 else 4)] ∧ ((rd (bankAt x.1) x.2.1).any fun t => sameT (strip t) (epiT x.2.2.1 x.2.2.2)) = true := by decide +kernel
theorem epiT_eval {ρ : Valuation} {B b o : Nat} (h1 : ρ 1036 = B) (hB : B + 371311872 ≤ 2 ^ 64) (hv : ρ 23468 = b) (hb : b ≤ 87) (ho : o ≤ 16814848) (two : Bool) (h2 : two = true → o = 8426240) : (epiT o two).eval ρ = B + (o + (if two then 8 else 4) * b) := by
  have hr := rest_eval (ρ := ρ) (v := 23468) (by omega)
  cases two
  · rw [epiT, show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval]
    simp only [Term.eval, op_wide32, op_add, h1, hr, hv, Bool.false_eq_true, ite_false]; omega
  · rw [epiT, wordT, show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval, h2 rfl]
    simp only [Term.eval, op_wide32, op_add, h1, hr, hv, ite_true]; omega

/-- The lines of the list that write below the pool's rows, by where. -/
theorem put_where : ∀ x ∈ putL, x.2.1 < 28 ∧ x.2.2 ≤ 28 ∨ x.2.1 = 128 ∧ x.2.2 = 136 ∨ 155357952 ≤ x.2.1 ∨ x = (292, 768, 896) ∨ x = (304, 17152, 17280) ∨ x = (306, 33536, 33664) ∨ x.2.1 = 37632 ∧ (x.1 = 573 ∨ x.1 = 845) ∨ 28 ≤ x.2.1 ∧ x.2.2 ≤ 60 ∨
    x.1 ∈ [4918, 4921, 4938] := by decide

namespace World
/-- A lane of the epilogue that adds to a block's word is in a task, and the block is an expert's. -/
theorem epi_block (hi : i < (W.runs t).length) (hp : W.Past t i) (h : W.pc t i ∈ [4918, 4921, 4938]) : W.ρ t i 23468 ≤ 87 ∧ OfExpert (rowsOf C (rows k)) (W.ρ t i 23468) := by
  have TN := told_all_right W
  have hr : 2930 ≤ W.pc t i ∧ W.pc t i < 4923 ∨ 4924 ≤ W.pc t i ∧ W.pc t i < 5395 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; omega
  obtain ⟨n, u, iu, -, h0, h4, -⟩ := epi_task hi hp hr
  have T := W.way t
  have hk : W.ρ t i 23460 ≠ 0 := by
    obtain ⟨m, g1, g2, g3⟩ := T.since_dom ep_task hi.le (by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; change 2925 ≤ W.pc t i ∧ W.pc t i < 5395; omega) (T.pc_lt hi)
    have g2 : W.pc t m = 2924 := g2
    obtain ⟨e1, e2, -, e4, -⟩ := ep_kind
    obtain ⟨m1, m2, m3, m4⟩ := T.at_ (q := 2923) (show m ≤ _ by omega) g2 (by decide) (e4.trans (by decide)) (by decide)
    have m2 : W.pc t (m - (2924 - 2923)) = 2923 := m2
    have hb := (took_br m3 m2 e1 e2).2 (by rw [show m - (2924 - 2923) + 1 = m by omega, g2]; decide)
    have e : W.ρ t i 23460 = W.ρ t (m - (2924 - 2923)) 23460 := T.hold_ans (K := 2920) (k := 0) (by decide) (by decide) (by omega) hi.le fun q h1 h2 h3 => by
      have h3 : W.pc t q = 2920 := h3
      rcases Nat.lt_or_ge q m with h5 | h5
      · rw [show q = m - (2924 - 2923) by omega, m2] at h3; cases h3
      · rcases Nat.lt_or_eq_of_le h5 with h5 | rfl
        · have := g3 q h5 h2.le; rw [show (W.st t q).pc = 2920 from h3] at this; revert this; decide
        · rw [g2] at h3; cases h3
    rw [e]; intro h0
    simp only [Term.eval, op_eq, h0] at hb
    revert hb; decide
  obtain ⟨y1, h1⟩ := h0.word (x' := 1) (by decide)
  obtain ⟨y2, h2⟩ := h0.word (x' := 2) (by decide)
  obtain ⟨y5, h5⟩ := h0.word (x' := 5) (by decide)
  obtain ⟨c1, c2, c3, -⟩ := post_words ⟨_, _, h0⟩ hk ⟨_, _, h1⟩ ⟨_, _, h2⟩ ⟨_, _, h4⟩ ⟨_, _, h5⟩
  rw [blocks_sum k C (by omega)] at c3
  exact ⟨(word_low TN h4).2.2 rfl, _, c1, _, c2, c3⟩

/-- **Every word that the blocks write behind the first 28 bytes is cleared**, but for the launch's last. -/
theorem Ended.zeros (E : W.Ended) {o : Nat} (h28 : 28 ≤ o) (h128 : o < 128 ∨ 136 ≤ o) (hlow : o < 155357952) : W.EndsAs (MegaMoe.buf o) 0 := by
  have TN := told_all_right W
  have ho : k.allocLoc 1 (bufA k + o) = some (MegaMoe.buf o) := W.set.arr_loc .buffer (show o < 371311872 by omega)
  refine rests_zero h28 h128 hlow fun {w t i j b rc} h1 h2 h3 h4 h5 hin h6 => ?_
  have hi := (List.getElem?_eq_some_iff.1 h2).1
  have here : ∀ {v s : Nat}, b.fp = gl k v s → v ≤ bufA k + o ∧ bufA k + o < v + s := fun h => by
    rw [h] at hin
    obtain ⟨j1, k1, k2⟩ := mem_gl hin
    have := KLaunch.allocLoc_inj k2 ho; omega
  rcases h6 with ⟨x, m1, m2, m3, m4⟩ | ⟨m1, -⟩
  · rcases put_where x m1 with h | h | h | rfl | rfl | rfl | ⟨h, hp⟩ | h | h
    · omega
    · omega
    · omega
    · simp only at m3 m4; exact E.clear_told (e := (o - 768) / 8) (by omega) (by omega) (by omega)
    · simp only at m3 m4; exact E.clear_total (e := (o - 17152) / 8) (by omega) (by omega) (by omega)
    · simp only at m3 m4; exact E.clear_ready (e := (o - 33536) / 8) (by omega) (by omega) (by omega)
    · rw [m2] at hp
      obtain ⟨R, f, uu, A, -, rfl, -⟩ := add_ev TN.toLanes h1 hp
      obtain ⟨e, he, q, hq, hb⟩ := seat_of_expert TN.each A.seat
      have := here rfl
      rw [hb] at this
      exact E.clear_tile he hq (x := (1007, 752, 37632, false)) (by decide) (by simp only [Bool.false_eq_true, ite_false]; omega) (by simp only [Bool.false_eq_true, ite_false]; omega)
    · exact E.clear_draws h28 (by omega)
    · rw [m2] at h
      obtain ⟨hb87, e, he, q, hq, hb⟩ := epi_block hi h4 h
      obtain ⟨y, hy, hpy⟩ : ∃ y ∈ epiL, W.pc t i = y.1 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h | h
        · exact ⟨_, .head _, h⟩
        · exact ⟨_, .tail _ (.head _), h⟩
        · exact ⟨_, .tail _ (.tail _ (.head _)), h⟩
      obtain ⟨g1, g2⟩ := epi_lines _ hy
      have hwi : ¬W.H.IsInit w := not_init_own h1
      have hwl : W.H.In w (MegaMoe.buf o) := by simp only [Exec.In, Exec.fp, h1, Ev.fp]; exact hin
      obtain ⟨t', i', j', b', rc', n1, -, -, -, -, -, -, y', n2, v, j2, n3, n4, -, n5⟩ := head_use TN hwl hwi ho hlow
      rw [h1] at n1; cases n1
      rw [hpy, g1, List.mem_singleton] at n2
      subst n2
      have Nx := W.nx (List.getElem?_eq_getElem hi)
      obtain ⟨tm, n6, n7⟩ := (Option.any_eq_true _ _).1 g2
      have hy2 : y.2.2.1 ≤ 16814848 ∧ (y.2.2.2 = true → y.2.2.1 = 8426240) ∧ ∃ r z, (z, r, y.2.2.1, y.2.2.2) ∈ tileL := (by decide : ∀ y ∈ epiL, y.2.2.1 ≤ 16814848 ∧ (y.2.2.2 = true → y.2.2.1 = 8426240)) y hy |>.imp_right fun h => ⟨h, by
        simp only [epiL, List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl
        · exact ⟨753, 1010, by decide⟩
        · exact ⟨752, 1008, by decide⟩
        · exact ⟨752, 1011, by decide⟩⟩
      obtain ⟨n8, n9, r, z, n10⟩ := hy2
      rw [rd_ok Nx.win Nx.lt32 Nx.on.2 (by rw [show (W.st t i).pc = y.1 from hpy]; exact n6), ← strip_eval, sameT_eq n7,
        epiT_eval (buf hi.le h4 (by have := (by decide : ∀ y ∈ epiL, 118 ≤ y.1) y hy; omega) ((W.way t).pc_lt hi)) (buf_room W).2.1 rfl hb87 n8 _ n9, hb] at n3
      have n3 := Option.some.inj n3
      simp only at n4
      exact E.clear_tile he hq n10 (by simp only; omega) (by simp only; omega)
  · obtain ⟨-, a2, a3, a4, a5⟩ := at335 hi h4 m1
    obtain ⟨_, n, rc', e1, e2, e3⟩ := own_pos h1
    cases e1
    rw [List.getElem?_eq_getElem hi] at e2; cases e2
    rw [a5] at e3
    have hb : b = ⟨gl k (bufA k + 21140224 + 4 * (17280 * C.expert (row t) + W.ρ t i 2708)) 4, .write (.strong .relaxed .sys) (row t + 1)⟩ := by
      match j, n, e3 with
      | 0, 0, e3 => simpa using e3.symm
      | 0, n + 1, e3 => simp at e3
      | j + 1, n, e3 => simp at e3
    have := here (by rw [hb])
    exact E.clear_slot a3 a4 (by omega) (by omega)
end World
end Lachesis.MegaMoe
