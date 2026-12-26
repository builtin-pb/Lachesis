import Kernels.MegaMoe.LackS4
import Kernels.MegaMoe.LackS5
import Kernels.MegaMoe.LackS6

/-! # Whose mark a waiting loader lacks -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv Finset

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

theorem kept_text : predT 1483 = [1482, 1492] ∧ (cutOf 1483).isSome ∧ headOf 1482 = 1472 ∧ (124064, some (Term.binary (.xor 64) (.var 123811) overT)) ∈ edge 1482 1483 ∧ (124064, some (Term.unary .mov (.var 11964))) ∈ edge 1492 1483 ∧ predT 1494 = [1473, 1478, 1493] := by decide +kernel

/-- If the two bits are not none, one is there. -/
theorem pair_some {ρ : Valuation} {x : Term} {X j : Nat} (hx : x.eval ρ = X) (hj : ρ 123809 = j) (h15 : j < 16) (h : (pairT x).eval ρ % 2 ^ 64 ≠ 0) : ∃ r < 2, X.testBit (2 * j + r) = true := by
  by_contra hc
  push Not at hc
  apply h
  have b0 : (X % 2 ^ 64).testBit (2 * j) = false := by rw [Nat.testBit_mod_two_pow]; simpa using fun _ => hc 0 (by decide)
  have b1 : (X % 2 ^ 64).testBit (2 * j + 1) = false := by rw [Nat.testBit_mod_two_pow]; simpa using fun _ => hc 1 (by decide)
  simp only [pairT, Term.eval, hx, hj]
  rw [op_shl _ _ _ (by decide) (by decide), show j * 2 ^ 1 % 2 ^ 32 = 2 * j by omega, op_shr _ _ _ (by omega) (by omega), op_and, and_three]
  have h4 : X % 2 ^ 64 / 2 ^ (2 * j) % 2 ^ 2 = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.zero_testBit, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    rcases (show i = 0 ∨ i = 1 ∨ 2 ≤ i by omega) with rfl | rfl | h
    · rw [Nat.zero_add, b0]; rfl
    · rw [Nat.add_comm 1, b1]; rfl
    · simp [show ¬i < 2 by omega]
  rw [show X % 2 ^ 64 / 2 ^ (2 * j) % 4 = 0 from h4]; rfl

namespace World
/-- **What a loader that polls had lacks one of its slice's two marks.** -/
theorem kept_lacks {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 1483) : W.ρ t i 123809 < 16 ∧ ∃ r < 2, (W.ρ t i 124064 % 2 ^ 64).testBit (2 * W.ρ t i 123809 + r) = false := by
  have TN := told_all_right W
  have T := W.way t
  have h16 := step_low hi hp (by omega)
  refine ⟨h16, ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := by
    cases i with
    | zero => exact absurd (T.pc0.symm.trans hpc) (by decide)
    | succ m => exact ⟨m, rfl⟩
  have hm : m < (W.runs t).length := by omega
  have hpm := hp.mono (Nat.le_succ m)
  obtain ⟨p1, p2, p3, p4, p5, -⟩ := kept_text
  obtain ⟨-, ⟨t2, t2'⟩, t3, t3'⟩ := loop_tests
  have hpr := came_from W hm hpc (by decide) p2
  rw [p1] at hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
  have k1 : W.ρ t (m + 1) 123809 = W.ρ t m 123809 := stays W hm (by decide) loop_owners.2.1 (by rw [hpc]; decide)
  have hb87 : ∀ {m}, m < (W.runs t).length → W.Past t m → 1472 ≤ W.pc t m → W.pc t m < 1534 → W.ρ t m 11140 ≤ 87 := fun h1 h2 h3 h4 => by
    obtain ⟨_, _, _, -, b2⟩ := la_word (p := 1380) (x := 4) (by simp) h1 h2 (by omega)
    exact (word_low TN b2).2.2 rfl
  rw [k1] at h16 ⊢
  -- a bit that is over turned is none
  have turn : ∀ {X q : Nat}, q < 32 → X.testBit q = true → ((X ^^^ 4294967295) % 2 ^ 64 % 2 ^ 64).testBit q = false := fun {X q} hq h => by
    rw [show (4294967295 : Nat) = 2 ^ 32 - 1 by rfl, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, h]
    simp [hq]
  rcases hpr with h | h
  · have e1 := edge_far W hm h hpc rfl p4 (by decide)
    have hc := T.passed1 (i := m) (p := 1482) (q := 1478) (r := 1131) (u := 1494) hm.le h (by decide) (by rw [p3]; decide) (by decide) t2 t2' (by decide)
    simp only [Term.eval, op_eq] at hc
    obtain ⟨r, r1, r2⟩ := pair_some (x := .var 123811) rfl rfl h16 fun h0 => by
      rw [ite_eq_left (by simpa [Term.eval] using h0)] at hc; cases hc
    refine ⟨r, r1, ?_⟩
    rw [e1, Term.eval, over_eval (hb87 hm hpm (by omega) (by omega)), Term.eval, op_xor]
    exact turn (by omega) r2
  · have e1 := edge_far W hm h hpc rfl p5 (by decide)
    have hc := (took_br hm h t3 t3').1 (by rw [hpc]; decide)
    have hX : (Term.binary (.xor 64) (.var 11964) overT).eval (W.ρ t m) = (W.ρ t m 11964 ^^^ 4294967295) % 2 ^ 64 := by
      rw [Term.eval, over_eval (hb87 hm hpm (by omega) (by omega)), Term.eval, op_xor]
    simp only [Term.eval, op_ne] at hc
    obtain ⟨r, r1, r2⟩ := pair_some (x := .binary (.xor 64) (.var 11964) overT) hX rfl h16 fun h0 => by
      apply hc; exact ite_eq_right (by simpa [Term.eval] using h0)
    refine ⟨r, r1, ?_⟩
    rw [e1, Term.eval, op_mov, Term.eval]
    rw [show (4294967295 : Nat) = 2 ^ 32 - 1 by rfl, Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_two_pow_sub_one] at r2
    rw [Nat.testBit_mod_two_pow]
    simp only [show 2 * W.ρ t m 123809 + r < 64 by omega, show 2 * W.ρ t m 123809 + r < 32 by omega, decide_true, Bool.true_and, Bool.xor_true, Bool.not_eq_true'] at r2 ⊢
    exact r2

/-- **One lane makes a mark, once.** -/
theorem mark_uniq {b : Nat} {w w' : W.E} {u u' : Thread k} {m m' : Nat} (h : W.MarkAt b w u m) (h' : W.MarkAt b w' u' m') (ha : amt W w = amt W w') : w = w' := by
  have TN := told_all_right W
  obtain ⟨n, s, z, a1, a2, a3, a4, a5⟩ := mark_is TN h
  obtain ⟨n', s', z', b1, b2, b3, b4, b5⟩ := mark_is TN h'
  have e1 : amt W w = 2 ^ (2 * s + rk u) := by unfold amt; rw [a5]
  have e2 : amt W w' = 2 ^ (2 * s' + rk u') := by unfold amt; rw [b5]
  have e3 : 2 * s + rk u = 2 * s' + rk u' := Nat.pow_right_injective (le_refl 2) (by simpa [e1, e2] using ha)
  have r1 := rk_lt u; have r2 := rk_lt u'
  obtain rfl : s = s' := by omega
  obtain ⟨c1, rfl⟩ := job_once a4 b4 (by decide)
  have e4 : u.1.val = u'.1.val := by
    have : rk u = rk u' := by omega
    unfold rk at this; unfold ld at c1; omega
  have hm : Mate u u' := ⟨Fin.ext e4, a2.trans b2.symm⟩
  obtain ⟨ok, -, tK, t2, -, mK, -, -, once, -⟩ := mark_line
  have hi : m < (W.runs u).length := ev_lt a5
  have hi' : m' < (W.runs u').length := ev_lt b5
  have hp := past_of a5; have hp' := past_of b5
  have back : ∀ {v : Thread k} {x : Nat}, x < (W.runs v).length → W.Past v x → W.pc v x = 4918 → 10 ≤ x ∧ W.pc v (x - 10) = 4908 ∧ cnt (W.st v) 2918 (x - 10) = cnt (W.st v) 2918 x := fun {v x} hx hpx hpc => by
    obtain ⟨-, d2, d3, -⟩ := sole hx hpc (W.clean hpx) ok
    have d2 : 10 ≤ x := d2
    refine ⟨d2, d3, (cnt_same (by omega) fun q h1 h2 => ?_).symm⟩
    have hh : headOf 4918 ≤ 4904 := by decide +kernel
    have := ((W.way v).stretch hx.le hpc (by decide)).2 (x - q) (by omega)
    rw [show x - (x - q) = q by omega] at this; rw [this]; omega
  obtain ⟨f1, f2, f3⟩ := back hi hp h.1
  obtain ⟨g1, g2, g3⟩ := back hi' hp' h'.1
  rw [epi_count (by omega)] at a3 b3
  have hc := round_one hm tK mK t2 once (by decide) (i := m - 10) (j := m' - 10) (by omega) (by omega) (hp.mono (by omega)) (hp'.mono (by omega)) f2 g2 (by omega)
  obtain rfl := W.same_lane hm (sole_led hi h.1 (W.clean hp) ok) (sole_led hi' h'.1 (W.clean hp') ok)
  have := (W.way u).visit_eq f2 g2 hc
  obtain rfl : m = m' := by omega
  obtain ⟨-, _, _, _, z0, -, i2, -⟩ := mark_ev a5 (by simp) h.1
  obtain ⟨rc, i3, i4⟩ := Option.bind_eq_some_iff.1 i2
  exact own_one i3 i4 a5 b5

/-- **Before the farewell only marks come to the word of marks.** -/
theorem marks_only (early : ∀ {e : W.E} {u : Thread k} {i2 j2 : Nat} {y : Ev Loc}, W.H.ev e = .own u (u, i2) j2 y → ¬Aft W u i2) {b : Nat} (hb : b ≤ 87) {w : W.E} {l : Loc} (hw : W.H.Writes w) (hl : l ∈ W.marks b) (hwl : W.H.In w l) : W.H.IsInit w ∨ ∃ u m, W.MarkAt b w u m := by
  by_cases hi : W.H.IsInit w
  · exact .inl hi
  right
  obtain ⟨j2, h1, h2⟩ := marks_mem (by omega) hl
  obtain ⟨u, m, j', x, rc, g1, g2, g3, g4, g5, g6 | ⟨y, g6, g7, g8, g9⟩ | ⟨-, g6, -⟩⟩ := writer hwl hi hw h2 (by omega)
  · exact absurd g6.2 (early g1)
  · have hpc : W.pc u m = 4918 := by
      have := (by decide : ∀ x ∈ putL, x.2.2 ≤ 8426240 ∨ 8426944 ≤ x.2.1 ∨ x.1 = 4918) y g6
      omega
    obtain ⟨-, b', x', n', _, k1, -, k2⟩ := mark_ev g1 (by simp) hpc
    have hM : W.MarkAt b' w u m := ⟨hpc, x', n', k2⟩
    obtain ⟨j3, k3, k4⟩ := marks_mem k1 ((mark_in hM l).1 hwl)
    have := KLaunch.allocLoc_inj h2 k4
    obtain rfl : b' = b := by omega
    exact ⟨u, m, hM⟩
  · omega

/-- **A mark that was made stands in the word's last value.** -/
theorem marks_last (S : W.Stopped) (early : ∀ {e : W.E} {u : Thread k} {i2 j2 : Nat} {y : Ev Loc}, W.H.ev e = .own u (u, i2) j2 y → ¬Aft W u i2) {b q : Nat} (hb : b ≤ 87) (hq : q < 64) {w0 : W.E} {u0 : Thread k} {m0 : Nat} (h0 : W.MarkAt b w0 u0 m0) (ha0 : amt W w0 = 2 ^ q) :
    ∃ w, W.H.fp w = W.marks b ∧ (∃ n, W.H.wv w = .num n ∧ n < 2 ^ 64 ∧ n.testBit q = true) ∧ ∀ w' l, l ∈ W.marks b → W.LastW w' l → w' = w := by
  classical
  have TN := W.told_all_right
  obtain ⟨-, h64, -⟩ := buf_room W
  have hfin : {a | ∃ u m, W.MarkAt b a u m}.Finite := W.he.finite_noninitial.subset fun a ha => by
    obtain ⟨u, m, -, x, n, h⟩ := ha; exact not_init_own h
  let A := hfin.toFinset
  have hA : ∀ {a}, a ∈ A ↔ ∃ u m, W.MarkAt b a u m := by simp [A]
  have wv : ∀ {a}, (∃ u m, W.MarkAt b a u m) → ∃ n q, q < 64 ∧ amt W a = 2 ^ q ∧ W.H.rv a = .num n ∧ W.H.wv a = .num ((n ^^^ 2 ^ q) % 2 ^ 64) := fun {a} ⟨u, m, ha⟩ => by
    obtain ⟨n, s, z, h1, -, -, -, h5⟩ := mark_is TN ha
    have := rk_lt u
    refine ⟨z, 2 * s + rk u, by omega, by unfold amt; rw [h5], (atom_facts h5).2.2, ?_⟩
    simp only [Exec.wv, h5, Exec.acc?, Op.mapR, Upd.eval, AtomOp.apply]
    have h6 : z % 2 ^ (8 * 8) < 2 ^ 64 := Nat.mod_lt _ (by decide)
    simp only [Option.map_some, Option.getD_some, Val.num.injEq, op_xor]
    first
    | rfl
    | (apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_mod_two_pow, Nat.testBit_xor]; by_cases hi : i < 64 <;> simp [hi])
  obtain ⟨g1, g2⟩ := gl_at W (v := bufA k + 8426240 + 8 * b) (w := 8) (by omega) (by omega)
  have hne : W.marks b ≠ [] := fun h => by rw [show gl k (bufA k + 8426240 + 8 * b) 8 = [] from h] at g1; cases g1
  have h8 : ∀ l ∈ W.marks b, (W.H.space l).bits = 8 := fun l hl => bits_gl (by omega) (by omega) hl
  have only := fun {w : W.E} {l : Loc} (hw : W.H.Writes w) (hl : l ∈ W.marks b) (hwl : W.H.In w l) => marks_only early hb hw hl hwl
  have hC : W.H.CountedFp (W.marks b) A := by
    refine ⟨hne, fun w l hw hl hwl => (only hw hl hwl).imp_right fun h => .inl (hA.2 h), fun a ha => ?_, fun a ha b hb => ?_, ⟨8, h8⟩, fun a ha m hm => ?_⟩
    · obtain ⟨n, q, -, -, -, h3⟩ := wv (hA.1 ha)
      obtain ⟨u, m, -, x, z, h5⟩ := hA.1 ha
      exact ⟨(atom_facts h5).2.1, (atom_wv h5).1, (atom_facts h5).1, not_init_own h5, by rw [h3]; exact fun h => by cases h⟩
    · obtain ⟨u, m, -, x, z, h5⟩ := hA.1 ha
      obtain ⟨u', m', -, x', z', h5'⟩ := hA.1 hb
      exact atomic_gpu h5 h5' rfl rfl
    · obtain ⟨n, q, -, -, -, h3⟩ := wv (hA.1 ha)
      rw [h3] at hm; cases hm
      have : ∀ fp : List Loc, (∀ l ∈ fp, (W.H.space l).bits = 8) → (fp.map fun l => (W.H.space l).bits).sum = 8 * fp.length := fun fp => by
        induction fp with
        | nil => intro _; rfl
        | cons x xs ih => intro hx; rw [List.map_cons, List.sum_cons, hx x (List.mem_cons_self ..), ih fun l hl => hx l (List.mem_cons_of_mem _ hl), List.length_cons]; ring
      rw [this _ h8, show (W.marks b).length = 8 from g1]
      exact Nat.mod_lt _ (by decide)
  have start : ∀ a ∈ A, (∀ l w, W.H.rf w l a → W.H.IsInit w) → ∃ n, W.H.rv a = .num n ∧ ∀ q < 64, (n.testBit q = true ↔ ∃ a ∈ (∅ : Finset W.E), amt W a = 2 ^ q) := fun a ha hinit => by
    obtain ⟨n, q, -, -, h2, -⟩ := wv (hA.1 ha)
    obtain ⟨u, m, hM⟩ := hA.1 ha
    refine ⟨n, h2, fun q hq => ?_⟩
    have hz : n % 2 ^ 64 = 0 := by
      rcases Reader.src (by omega) (.inl ⟨u, m, hM⟩) h2 with h | ⟨w, _, _, -, h3, h4⟩
      · exact h
      · obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil _ hne
        exact absurd (hinit _ _ (h4 l ((mark_in hM l).2 hl))) h3
    have : (n % 2 ^ 64).testBit q = n.testBit q := by rw [Nat.testBit_mod_two_pow]; simp [hq]
    rw [← this, hz]; simp
  have step : ∀ a ∈ A, ∀ B ⊆ A, a ∉ B → (∃ n, W.H.rv a = .num n ∧ ∀ q < 64, (n.testBit q = true ↔ ∃ a ∈ B, amt W a = 2 ^ q)) → ∃ n, W.H.wv a = .num n ∧ ∀ q < 64, (n.testBit q = true ↔ ∃ x ∈ insert a B, amt W x = 2 ^ q) := fun a ha B hB haB h => by
    obtain ⟨n, h1, h2⟩ := h
    obtain ⟨n', q0, h3, h4, h5, h6⟩ := wv (hA.1 ha)
    obtain rfl : n = n' := Val.num.inj (h1.symm.trans h5)
    refine ⟨_, h6, fun q hq => ?_⟩
    have inj : ∀ {x y : Nat}, (2 : Nat) ^ x = 2 ^ y ↔ x = y := fun {x y} => ⟨fun h => Nat.pow_right_injective (le_refl 2) h, fun h => h ▸ rfl⟩
    rw [Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_two_pow]
    simp only [hq, decide_true, Bool.true_and, mem_insert, exists_eq_or_imp, h4, inj]
    by_cases hqq : q0 = q
    · subst hqq
      have : n.testBit q0 = false := by
        rw [Bool.eq_false_iff]
        intro h7
        obtain ⟨x, x1, x2⟩ := (h2 q0 hq).1 h7
        obtain ⟨u, m, hu⟩ := hA.1 (hB x1)
        obtain ⟨u', m', hu'⟩ := hA.1 ha
        exact haB (mark_uniq hu hu' (x2.trans h4.symm) ▸ x1)
      simp [this]
    · simp only [hqq, decide_false, Bool.xor_false, false_or]; exact h2 q hq
  have hw0 : w0 ∈ A := hA.2 ⟨u0, m0, h0⟩
  obtain ⟨w, w1, w2, ⟨n, w3, w4⟩, w5⟩ := last_counted S hC (fun hw hl hwl => (only hw hl hwl).imp_right hA.2) ⟨w0, hw0⟩ (P := fun B v => ∃ n, v = .num n ∧ ∀ q < 64, (n.testBit q = true ↔ ∃ a ∈ B, amt W a = 2 ^ q)) start step
  obtain ⟨n', q', -, -, -, h6⟩ := wv (hA.1 w1)
  rw [w3] at h6
  exact ⟨w, w2, ⟨n, w3, by rw [Val.num.inj h6]; exact Nat.mod_lt _ (by decide), (w4 q hq).2 ⟨w0, hw0, ha0⟩⟩, w5⟩
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.kept_lacks
#print axioms Lachesis.MegaMoe.World.mark_uniq
#print axioms Lachesis.MegaMoe.World.marks_last
