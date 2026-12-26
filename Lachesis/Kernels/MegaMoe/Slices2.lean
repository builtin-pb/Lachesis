import Kernels.MegaMoe.SlicesM
import Kernels.MegaMoe.Short5

/-! # The marks on a block's slices: who makes them, and who has heard them -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat}

/-- The mark of a slice, by one of the pair's blocks. -/
def markT : Term := .binary (.shl 64) (.lit 1) (.binary (.or 32) (.binary (.shl 32) (.var 23532) (.lit 1)) (.ternary .selp (.lit 1) (.lit 0) (.binary (.setp .ne 32 false) (.unary .mov (.var 0)) (.lit 0))))
theorem mark4423 : rd (bankAt 4918) (.reg 4423) = some markT := by decide +kernel
theorem slot_num : ∀ s < 16, ∀ r < 2, AluOp.apply (.shl 64) [1, AluOp.apply (.or 32) [AluOp.apply (.shl 32) [s, 1], AluOp.apply .selp [1, 0, AluOp.apply (.setp .ne 32 false) [r, 0]]]] = 2 ^ (2 * s + r) := by decide +kernel
theorem mark_eval {ρ : Valuation} {s r : Nat} (hs : ρ 23532 = s) (hr : ρ 0 = r) (h1 : s < 16) (h2 : r < 2) : markT.eval ρ = 2 ^ (2 * s + r) := by
  simp only [markT, Term.eval, hs, hr, op_mov]; exact slot_num s h1 r h2

namespace World
/-- **A word of its round's task, as a thread that hears tasks holds it**, from the line that loads it on until it loads it again. -/
theorem con_word {t : Thread k} {i p x m a K dj : Nat} {D : List (Nat × Nat)} (hx : (p, x, m, a) ∈ infos) (hm : 0 < m) (h8 : x < 8) (hdj : (Instr.dsts (line p).2)[0]? = some dj) (hK : (lp t).K = K) (hd : domOk p D = true) (hD : ∀ q, within D q = true → q ≠ K ∧ q ≠ p) (hpK : p ≠ K) (hpl : p < len) (hi : i < (W.runs t).length) (hp : W.Past t i) (hr : within D (W.pc t i) = true) :
    ∃ n u iu, rnd W t i = n + 1 ∧ Told8 W t.1 n x (W.ρ t i (ans p 0)) u iu := by
  have T := W.way t
  obtain ⟨m', g1, g2, g3⟩ := T.since_dom hd hi.le hr (T.pc_lt hi)
  have g2 : W.pc t m' = p := g2
  have hml : m' < (W.runs t).length := by omega
  obtain ⟨n, y, u, iu, e1, e2, e3⟩ := read_task hx hml (hp m' g1) (hp.mono g1.le) g2 hm hdj (by omega)
  refine ⟨n, u, iu, ?_, ?_⟩
  · rw [← e1]
    refine cnt_same g1.le fun q h1 h2 => ?_
    rw [hK]
    rcases Nat.lt_or_eq_of_le h1 with h1 | h1
    · exact (hD _ (g3 q h1 h2.le)).1
    · subst h1; change W.pc t m' ≠ K; rw [g2]; exact hpK
  · have : W.ρ t i (ans p 0) = y := by
      rw [T.hold_ans (K := p) (i := m' + 1) (by decide) hpl g1 hi.le fun q h3 h4 h5 => (hD _ (g3 q h3 h4.le)).2 h5]
      rw [ans_is W hml (by unfold ans; unfold len at hpl; omega) (by rw [g2]; unfold ans; omega), g2, Nat.sub_self, hdj, Option.bind_some, e2]; rfl
    rw [this]; exact e3

/-- How large a task's words are. -/
theorem word_low (TN : Totals W N) {c n x y : Nat} {u : Thread k} {iu : Nat} (h : Told8 W c n x y u iu) : (x = 0 → y ≤ 2) ∧ (x = 3 → y ≤ 15) ∧ (x = 4 → y ≤ 87) := by
  obtain ⟨h1, h2, -, -, -, -, h7⟩ := h
  have K := (wide (F := []) rfl schedT_ok schedG_ok h1.le h2 (sched_given (sums_given TN) iu h1.le h2)).1
  have Q : ∀ v b, (v, (⟨0, 0, b, 1, 0⟩ : Iv)) ∈ schedT → W.ρ u iu v % 2 ^ 32 ≤ b := fun v b h => by
    obtain ⟨y, e, -, g, -⟩ := K (v, ⟨0, 0, b, 1, 0⟩) (List.mem_append_left _ h)
    have e : W.ρ u iu v = 0 + y := e
    exact (Nat.mod_le ..).trans (by rw [e, Nat.zero_add]; exact g)
  rcases h7 with ⟨-, tm, h8, rfl⟩ | ⟨-, rfl⟩
  swap
  · omega
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩ <;> subst e
  · obtain rfl : Term.var 138404 = tm := Option.some.inj h8
    exact Q 138404 2 (by simp [schedT])
  · obtain rfl : Term.var 138400 = tm := Option.some.inj h8
    exact Q 138400 15 (by simp [schedT])
  · obtain rfl : Term.var 138401 = tm := Option.some.inj h8
    exact Q 138401 87 (by simp [schedT])

theorem epi_lp {t : Thread k} (h : 8 ≤ wp t) : (lp t).K = 2918 := by
  unfold lp lpOf
  rw [show Nat.beq (wp t) 4 = false by rw [beq_dec]; simp; omega, show Nat.beq (wp t) 5 = false by rw [beq_dec]; simp; omega, show Nat.beq (wp t) 6 = false by rw [beq_dec]; simp; omega]; rfl
theorem epi_doms : domOk 2920 [(2921, 4923), (4924, 5395)] = true ∧ domOk 2921 [(2922, 4923), (4924, 5395)] = true ∧ domOk 2929 [(2930, 4923), (4924, 5395)] = true ∧ domOk 2959 [(2960, 4924)] = true := by decide +kernel
theorem kind_split : line 2959 = (some (2319, true), .bra 4924) ∧ look (bankAt 2959) 2319 = some (.binary (.setp .ne 32 false) (.binary (.and 32) (.var 23460) (.lit 4294967293)) (.lit 1)) := by decide +kernel
/-- **The task of a lane of the epilogue**, behind its loads: its kind, block and slice. -/
theorem epi_task {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hr : 2930 ≤ W.pc t i ∧ W.pc t i < 4923 ∨ 4924 ≤ W.pc t i ∧ W.pc t i < 5395) :
    ∃ n u iu, rnd W t i = n + 1 ∧ Told8 W t.1 n 0 (W.ρ t i 23460) u iu ∧ Told8 W t.1 n 4 (W.ρ t i 23468) u iu ∧ Told8 W t.1 n 3 (W.ρ t i 23532) u iu := by
  have hw := epi_warp hi hp (by omega)
  have hK := epi_lp hw
  have hin : ∀ {a}, a ≤ 2930 → 2920 < a → within [(a, 4923), (4924, 5395)] (W.pc t i) = true := fun {a} ha _ => by
    simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; omega
  have hD : ∀ {a p}, 2918 < a → p < a ∧ a ≤ 2930 → ∀ q, within [(a, 4923), (4924, 5395)] q = true → q ≠ 2918 ∧ q ≠ p := fun {a p} h1 h2 q h => by
    simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h; omega
  obtain ⟨n, u, iu, a1, a2⟩ := con_word (p := 2920) (x := 0) (m := 1) (a := 140448) (by decide) (by decide) (by decide) rfl hK epi_doms.1 (hD (by decide) (by decide)) (by decide) (by decide) hi hp (hin (by decide) (by decide))
  obtain ⟨n1, u1, iu1, b1, b2⟩ := con_word (p := 2921) (x := 4) (m := 1) (a := 140448) (by decide) (by decide) (by decide) rfl hK epi_doms.2.1 (hD (by decide) (by decide)) (by decide) (by decide) hi hp (hin (by decide) (by decide))
  obtain ⟨n2, u2, iu2, c1, c2⟩ := con_word (p := 2929) (x := 3) (m := 1) (a := 140448) (by decide) (by decide) (by decide) rfl hK epi_doms.2.2.1 (hD (by decide) (by decide)) (by decide) (by decide) hi hp (hin (by decide) (by decide))
  obtain rfl : n = n1 := by omega
  obtain rfl : n = n2 := by omega
  obtain ⟨rfl, rfl⟩ := told_one a2 b2
  obtain ⟨rfl, rfl⟩ := told_one a2 c2
  exact ⟨n, u, iu, a1, a2, b2, c2⟩

/-- **What line 4918 marks**: the slice of its task, one of the first matrix, for its block of the pair. -/
theorem mark_at (TN : Totals W N) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 4918) :
    ∃ n b s, s < 16 ∧ b ≤ 87 ∧ wp t = 8 ∧ rnd W t i = n + 1 ∧ Job W t.1 n 1 b s ∧ (W.st t i).val (env k d t) (.disp 4421 64 0) = some (bufA k + 8426240 + 8 * b) ∧ (W.st t i).val (env k d t) (.reg 4423) = some (2 ^ (2 * s + rk t)) := by
  obtain ⟨n, u, iu, h1, h2, h3, h4⟩ := epi_task hi hp (by omega)
  have hb := (word_low TN h3).2.2 rfl
  have hs := (word_low TN h4).2.1 rfl
  have h24 : 24 ≤ W.pc t i := by omega
  have hf := (fit hi.le hp h24).1
  have Nx := W.nx (List.getElem?_eq_getElem hi)
  have hw : wp t = 8 := by
    have h5 := role hi hp h24
    rw [hpc] at h5
    have := (by decide +kernel : ∀ w < 16, ∀ r < 2, (roleAt 4918).testBit (2 * w + r) = true → w = 8)
    exact this _ (W.wp_lt t) _ (rk_lt t) h5
  -- the kind
  have hk : W.ρ t i 23460 = 1 := by
    obtain ⟨m, g1, g2, g3⟩ := (W.way t).since_dom epi_doms.2.2.2 hi.le (show within _ (W.pc t i) = true by rw [hpc]; decide) ((W.way t).pc_lt hi)
    have g2 : W.pc t m = 2959 := g2
    have g4 := g3 (m + 1) (by omega) (by omega)
    have hc := (took_br (by omega) g2 kind_split.1 kind_split.2).2 fun h => by rw [show (W.st t (m + 1)).pc = 4924 from h] at g4; revert g4; decide
    have e1 : W.ρ t i 23460 = W.ρ t m 23460 := (W.way t).hold_ans (K := 2920) (k := 0) (by decide) (by decide) g1.le hi.le fun q h1 h2 h3 => by
      rcases Nat.lt_or_eq_of_le h1 with h1 | h1
      · have := g3 q h1 h2.le; rw [h3] at this; revert this; decide
      · subst h1; rw [show (W.st t m).pc = 2959 from g2] at h3; cases h3
    have h2' := (word_low TN h2).1 rfl
    rw [e1] at h2' ⊢
    simp only [Term.eval, op_and, op_ne] at hc
    generalize W.ρ t m 23460 = z at *
    interval_cases z
    · exact absurd hc (by decide)
    · rfl
    · exact absurd hc (by decide)
  rw [hk] at h2
  refine ⟨n, _, _, by omega, hb, hw, h1, ⟨⟨u, iu, h2⟩, ⟨u, iu, h3⟩, ⟨u, iu, h4⟩⟩, ?_, ?_⟩
  · obtain ⟨tm, h5, h6⟩ := (Option.any_eq_true _ _).1 line4918.2.1
    rw [rd_ok Nx.win Nx.lt32 Nx.on.2 (a := .disp 4421 64 0) (by rw [show (W.st t i).pc = 4918 from hpc]; exact h5), ← strip_eval, sameT_eq h6, word_eval (buf hi.le hp (by omega) (by rw [hpc]; decide)) (buf_room W).2.1 (by omega), Nat.mod_eq_of_lt (by omega)]
  · rw [rd_ok Nx.win Nx.lt32 Nx.on.2 (a := .reg 4423) (by rw [show (W.st t i).pc = 4918 from hpc]; exact mark4423), mark_eval rfl (show W.ρ t i 0 = rk t from (hf.base 0 rfl).trans rfl) (by omega) (rk_lt t)]

/-- **A mark as an event, with its task.** -/
theorem mark_is (TN : Totals W N) {b : Nat} {w : W.E} {u : Thread k} {m : Nat} (h : W.MarkAt b w u m) :
    ∃ n s z, s < 16 ∧ wp u = 8 ∧ rnd W u m = n + 1 ∧ Job W u.1 n 1 b s ∧ W.H.ev w = .own u (u, m) 0 (.acc ⟨W.marks b, .rmw (.strong (.relaxed, .release) .gpu) (.atom (.alu (.xor 64)) [2 ^ (2 * s + rk u)] 8) none (.num z)⟩) := by
  obtain ⟨hpc, x, z, hw⟩ := h
  obtain ⟨_, n0, rc, e1, e2, e3⟩ := own_pos hw
  cases e1
  have hi := (List.getElem?_eq_some_iff.1 e2).1
  obtain ⟨n, b', s, h1, h2, h3, h4, h5, h6, h7⟩ := mark_at TN hi (past_of hw) hpc
  obtain ⟨-, h64, h16⟩ := buf_room W
  obtain ⟨u0, y, k1, k2⟩ := one_red' W e2 (valid_of_ev hw (by simp) e2) ((congrArg line hpc).trans line4918.1) h6 (by omega) (by omega) (by omega) (by decide)
  rw [h7] at k1
  obtain rfl := Option.some.inj k1
  rw [k2] at e3
  have hlt : 2 ^ (2 * s + rk u) < 2 ^ (8 * 8) := Nat.pow_lt_pow_right (by decide) (by have := rk_lt u; omega)
  rw [Nat.mod_eq_of_lt hlt] at e3
  match n0, e3 with
  | 0, e3 =>
    simp only [List.getElem?_cons_zero, Option.bind_some, Option.some.injEq, Ev.acc.injEq] at e3
    have e4 := congrArg (·.fp) e3
    have e5 := congrArg (·.op) e3
    simp only [Op.rmw.injEq, Upd.atom.injEq, List.cons.injEq, and_true, true_and] at e4 e5
    obtain ⟨rfl, rfl⟩ := e5
    -- one word, one block
    have hb : b' = b := by
      obtain ⟨l, h8, h9⟩ := (gl_at W (v := bufA k + 8426240 + 8 * b') (w := 8) (by omega) (by omega)).2 0 (by decide)
      have h10 : l ∈ W.marks b := by rw [← e4]; exact List.mem_of_getElem? h8
      by_cases hb : b < 88
      · obtain ⟨j, h11, h12⟩ := marks_mem hb h10
        have := KLaunch.allocLoc_inj h9 h12
        omega
      · obtain ⟨j, h11, h12⟩ := mem_gl h10
        have := KLaunch.allocLoc_inj h9 h12
        omega
    subst hb
    exact ⟨n, s, z, h1, h3, h4, h5, hw⟩
  | n0 + 1, e3 => simp at e3

theorem hop_sync {a q : W.E} {t t' : Thread k} {r r' : Thread k × Nat} {j j' : Nat} {fp : List Loc} {u : Upd} {v v' : Val} {c : Cond} (h1 : W.H.ev a = .own t r j (.acc ⟨fp, .rmw (.strong (.relaxed, .release) .gpu) u none v⟩)) (h2 : W.H.ev q = .own t' r' j' (.acc ⟨fp, .read (.strong .acquire .gpu) (.wait c) v'⟩)) (h : Relation.TransGen W.H.Hop a q) : W.H.BasePath a q := by
  have hne : a ≠ q := by rintro rfl; exact W.ha.time.1 a (hops_before h)
  exact (Exec.Sync.of_obs (.inl h) (by simp [Exec.rel, Exec.acc?, h1, Op.rel]) (Exec.heads_own h2 rfl fun _ => rfl) (by simp [Exec.acq, Exec.acc?, h2, Op.acq]) (.of_acc h1 h2 (.inr ⟨by simp [ScopeIncludes, scope?, acc?, h1, Op.scope?], by simp [ScopeIncludes, scope?, acc?, h2, Op.scope?]⟩)) hne).base (not_restrictedFence_acc h1) (not_restrictedFence_acc h2)

end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.mark_is
