import Kernels.MegaMoe.ProdT
import Kernels.MegaMoe.CellsO

/-! # The products of a round follow one another

The elected lane does each step's four products. So before a product that is not a round's first comes, of all products of that thread, the one before it: the step's quarter before, or the last quarter of the step before. -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {t : Thread k} {i j δ n : Nat}

namespace World
/-- From a line back to the head of its block, and to the line from which the thread came there. -/
theorem came_back (D : List (Nat × Nat)) {p q : Nat} (hi : i ≤ (W.runs t).length) (hpc : W.pc t i = p) (hl : p < len) (h1 : headOf p = q) (h2 : q ≤ p) (h0 : 0 < q) (hq : (cutOf q).isSome) (hD : ((List.range (p - q + 1)).all fun j => within D (q + j)) = true) :
    ∃ m, m + 1 ≤ i ∧ m < (W.runs t).length ∧ W.pc t m ∈ predT q ∧ W.pc t (m + 1) = q ∧ ∀ x, m < x → x ≤ i → within D (W.pc t x) = true := by
  obtain ⟨g1, g2⟩ := (W.way t).stretch hi hpc hl
  rw [h1] at g1 g2
  have g3 : W.pc t (i - (p - q)) = q := by have := g2 (p - q) le_rfl; rw [show p - (p - q) = q by omega] at this; exact this
  obtain ⟨m, hm⟩ : ∃ m, i - (p - q) = m + 1 := by
    cases h : i - (p - q) with
    | zero => rw [h] at g3; have := (W.way t).pc0.symm.trans g3; omega
    | succ m => exact ⟨m, rfl⟩
  rw [hm] at g3
  refine ⟨m, by omega, by omega, came_from W (by omega) g3 (by omega) hq, g3, fun x x1 x2 => ?_⟩
  have h3 := g2 (i - x) (by omega)
  rw [show i - (i - x) = x by omega] at h3
  rw [show W.pc t x = _ from h3]
  have := List.all_eq_true.1 hD (p - (i - x) - q) (List.mem_range.2 (by omega))
  rwa [show q + (p - (i - x) - q) = p - (i - x) by omega] at this

/-- The steps' elections, the branches behind them, and where these go. -/
def turnsAt : List (Nat × Nat) := [(2140, 2197), (2239, 2294)]
theorem turns_ok : ∀ x ∈ turnsAt, (∀ p ∈ predT x.2, p = x.1 + 4 ∨ p = x.2 - 1) ∧ soleOk x.1 (x.1 + 37) = true ∧ x.2 < len ∧ (cutOf x.2).isSome ∧ headOf (x.1 + 4) ≤ x.1 ∧ x.1 + 5 < x.2 ∧
    ∃ r, line (x.1 + 4) = (some (r, true), .bra x.2) ∧ look (bankAt (x.1 + 4)) r = some (.binary (.setp .eq 32 false) (.var (ans (x.1 + 1) 0)) (.lit 0)) := by
  intro x hx
  simp only [turnsAt, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide, 1645, by decide +kernel, by decide +kernel⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide, 1724, by decide +kernel, by decide +kernel⟩

/-- **The elected lane goes through each step's products.** -/
theorem passes {K E m : Nat} (hx : (K, E) ∈ turnsAt) (he : led k d t = ln t) (hm : m < (W.runs t).length) (hp : W.Past t m) (hpc : W.pc t (m + 1) = E) (hin : W.pc t m ∈ predT E) : W.pc t m = E - 1 := by
  have T := W.way t
  obtain ⟨a1, a2, a3, a4, a5, a6, r, b1, b2⟩ := turns_ok _ hx
  simp only at a1 a2 a3 a4 a5 a6 b1 b2
  rcases a1 _ hin with h | h
  swap
  · exact h
  exfalso
  have c1 := (took_br hm h b1 b2).1 (by rw [hpc]; omega)
  obtain ⟨g1, g2, g3, g4⟩ := T.at_ (q := K) hm.le h (by omega) a5 (by omega)
  obtain ⟨f1, f2, f3, f4⟩ := T.at_ (q := K + 1) hm.le h (by omega) (by omega) (by omega)
  rw [show K + 4 - K = 4 by omega] at g1 g2 g3 g4
  rw [show K + 4 - (K + 1) = 3 by omega, show m - 3 = m - 4 + 1 by omega] at f2 f3 f4
  obtain ⟨x, c, a, mm, t0, l1, l2, l3, l4, l5⟩ := sole_lines a2
  obtain ⟨-, h18⟩ := mark (j := m - 4) (by omega) g2 f2 (W.clean (hp.mono (by omega))) l1 l2 l3 l4 l5
  have h11 := T.still' (q := K + 2) hm.le h (by omega) (by omega) (by omega) (t := .var (ans (K + 1) 0)) (by simp only [Term.avoids, Bool.or_eq_true, blt_dec, ble_dec, decide_eq_true_eq]; unfold ans; omega)
  rw [show K + 4 - (K + 2) = 2 by omega, show m - 2 = m - 4 + 1 + 1 by omega] at h11
  change W.ρ t m (ans (K + 1) 0) = W.ρ t (m - 4 + 1 + 1) (ans (K + 1) 0) at h11
  rw [ite_eq_left he] at h18
  simp only [Term.eval, op_eq, h11, h18] at c1
  exact c1 (by decide)

theorem step_between {a b : Nat} (hab : a ≤ b) {D : List (Nat × Nat)} (hD : within D 2135 = false ∧ within D 2234 = false) (h6 : wp t = 6 ∧ rk t = 0) (ha : W.pc t a ∈ mmaLs) (h : ∀ x, a < x → x < b → within D (W.pc t x) = true) : a < b → stp W t b = stp W t a := by
  intro hlt
  unfold stp; rw [h6.1, h6.2]
  have : ∀ y, a ≤ y → y ≤ b → cntL (stLs 6 0) (W.st t) y = cntL (stLs 6 0) (W.st t) a := by
    intro y
    induction y with
    | zero => intro h1 _; rw [show a = 0 by omega]
    | succ y ih =>
      intro h1 h2
      rcases Nat.lt_or_eq_of_le h1 with h3 | h3
      swap
      · rw [h3]
      simp only [cntL]
      rw [ih (by omega) (by omega), ite_eq_right, Nat.add_zero]
      intro hm
      have hm : W.pc t y = 2135 ∨ W.pc t y = 2234 := by simpa [stLs] using hm
      rcases Nat.lt_or_eq_of_le (show a ≤ y by omega) with h4 | rfl
      · have := h y h4 (by omega)
        rcases hm with e | e <;> rw [e] at this
        · rw [hD.1] at this; cases this
        · rw [hD.2] at this; cases this
      · rcases hm with e | e <;> rw [e] at ha <;> revert ha <;> decide
  exact this b hab le_rfl

/-- The wait behind which such a line stands: the first of a turn's two for the lines before 2235, the second for the others. -/
theorem mat_wait (hi : i < (W.runs t).length) (hp : W.Past t i) (h : W.pc t i ∈ matLs) : ∃ n q jw, W.rnd t i = n + 1 ∧ 16 * n + 1 ≤ stp W t i ∧ (W.pc t i < 2235 ∧ q = 2135 ∨ 2235 ≤ W.pc t i ∧ q = 2234) ∧ W.pc t i - q ≤ i ∧ jw = i - (W.pc t i - q) ∧ q < W.pc t i ∧ W.pc t jw = q ∧ stp W t i = stp W t jw + 1 ∧ ∀ m, jw ≤ m → m ≤ i → W.pc t m = q + (m - jw) := by
  obtain ⟨n, q, m1, m2, m3, m4, m5, m6, m7, m8, m9⟩ := mat_step hi hp h
  obtain ⟨h6, hrk⟩ := solo_role hi hp (List.mem_append_left _ h)
  obtain ⟨jw, hjw⟩ : ∃ jw, jw = i - (W.pc t i - q) := ⟨_, rfl⟩
  rw [← hjw] at m7 m8 m9
  refine ⟨n, q, jw, m1, m2, ?_, m6, hjw, m5, m7, m8, m9⟩
  have h23 : W.pc t i ≤ 2196 ∨ 2235 ≤ W.pc t i := (by decide : ∀ p ∈ matLs, p ≤ 2196 ∨ 2235 ≤ p) _ h
  rcases m4 with rfl | rfl
  swap
  · exact .inr ⟨by omega, rfl⟩
  refine .inl ⟨?_, rfl⟩
  by_contra hc
  have wait : ∀ x, W.pc t x ∈ stLs 6 0 → cntL (stLs 6 0) (W.st t) (x + 1) = cntL (stLs 6 0) (W.st t) x + 1 := fun x hx => by
    simp only [cntL]; rw [ite_eq_left (show (W.st t x).pc ∈ _ from hx)]
  have h1 := wait jw (by rw [m7]; decide)
  have h2 := wait (jw + 99) (by rw [m9 (jw + 99) (by omega) (by omega), show 2135 + (jw + 99 - jw) = 2234 by omega]; decide)
  have h3 := cntL_mono (st := W.st t) (L := stLs 6 0) (show jw + 1 ≤ jw + 99 by omega)
  have h4 := cntL_mono (st := W.st t) (L := stLs 6 0) (show jw + 99 + 1 ≤ i by omega)
  unfold stp at m8; rw [h6, hrk] at m8; omega

/-- **The product before.** -/
theorem prev_mul (hi : i < (W.runs t).length) (hp : W.Past t i) (hx : (W.pc t i, δ, j) ∈ mulL) (hn : W.rnd t i = n + 1) (h : ¬(stp W t i = 16 * n + 1 ∧ j = 0)) :
    ∃ i' δ' j', i' < i ∧ (W.pc t i', δ', j') ∈ mulL ∧ W.rnd t i' = n + 1 ∧ 4 * stp W t i' + j' + 1 = 4 * stp W t i + j ∧ ∀ m, i' < m → m < i → W.pc t m ∉ mmaLs := by
  have T := W.way t
  have hmm := (mul_lines.1 _ hx).1
  have hmat : W.pc t i ∈ matLs := List.mem_append_left _ hmm
  obtain ⟨h6, hrk⟩ := solo_role hi hp (List.mem_append_left _ hmat)
  obtain ⟨n0, q, jw, m1, m2, m4, m6, hjw, m5, m7, m8, m9⟩ := mat_wait hi hp hmat
  obtain rfl : n = n0 := by omega
  have h23 : W.pc t i < 2300 := (by decide : ∀ p ∈ mmaLs, p < 2300) _ hmm
  have hjwi : jw < i := by omega
  have hK : (lp t).K = 2066 := by unfold lp lpOf; rw [h6, hrk]; rfl
  have rnd_same : ∀ {a : Nat} {D : List (Nat × Nat)}, a < i → within D 2066 = false → W.pc t a ∈ mmaLs → (∀ x, a < x → x < i → within D (W.pc t x) = true) → W.rnd t a = n + 1 := fun {a D} h1 h2 h3 h4 => by
    rw [← m1]
    refine (cnt_same h1.le fun x x1 x2 hc => ?_).symm
    rw [hK] at hc
    rcases Nat.lt_or_eq_of_le x1 with x3 | rfl
    · have := h4 x x3 x2; rw [show W.pc t x = 2066 from hc, h2] at this; cases this
    · rw [show W.pc t a = 2066 from hc] at h3; revert h3; decide
  -- within the step
  by_cases hj : j = 0
  swap
  · have key : ∀ x ∈ mulL, x.2.2 ≠ 0 → ∃ y ∈ mulL, y.2.2 + 1 = x.2.2 ∧ y.1 < x.1 ∧ (2235 ≤ x.1 → 2234 < y.1) ∧ 2135 < y.1 ∧ (x.1 < 2235 → x.1 ≤ 2234) ∧ ∀ z ∈ mmaLs, y.1 < z → x.1 ≤ z := by decide +kernel
    obtain ⟨y, y1, y2, y3, y4, y5, y7, y8⟩ := key _ hx hj
    simp only at y2 y3 y4 y7 y8
    have y6 := (mul_lines.1 _ y1).1
    have hpc' := m9 (i - (W.pc t i - y.1)) (by omega) (by omega)
    rw [show q + (i - (W.pc t i - y.1) - jw) = y.1 by omega] at hpc'
    have mid : ∀ m, i - (W.pc t i - y.1) < m → m < i → W.pc t m ∉ mmaLs ∧ within [(2136, 2234), (2235, 2300)] (W.pc t m) = true := fun m a1 a2 => by
      have a3 := m9 m (by omega) a2.le
      refine ⟨fun hc => by have := y8 _ hc (by omega); omega, ?_⟩
      simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, Bool.or_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; omega
    have hlt : i - (W.pc t i - y.1) < i := by omega
    refine ⟨i - (W.pc t i - y.1), y.2.1, y.2.2, hlt, by rw [hpc']; exact y1, rnd_same hlt (by decide) (by rw [hpc']; exact y6) fun x a1 a2 => (mid x a1 a2).2, ?_, fun m a1 a2 => (mid m a1 a2).1⟩
    have := step_between hlt.le (D := [(2136, 2234), (2235, 2300)]) (by decide) ⟨h6, hrk⟩ (by rw [hpc']; exact y6) (fun x a1 a2 => (mid x a1 a2).2) hlt
    omega
  -- the step before
  subst hj
  have hled := solo_lane hi hp (List.mem_append_left _ hmat)
  suffices H : ∃ i' D, i' < jw ∧ (W.pc t i' = 2196 ∨ W.pc t i' = 2293) ∧ (within D 2066 = false ∧ within D 2135 = false ∧ within D 2234 = false ∧ mmaLs.all (fun p => !within D p) = true) ∧ ∀ x, i' < x → x < jw → within D (W.pc t x) = true by
    obtain ⟨i', D, c1, c2, ⟨c3, c4, c5, c6⟩, c7⟩ := H
    have c8 : ∃ δ', (W.pc t i', δ', 3) ∈ mulL := by rcases c2 with h | h <;> rw [h] <;> [exact ⟨0, by decide⟩; exact ⟨1, by decide⟩]
    obtain ⟨δ', c8⟩ := c8
    have c9 := (mul_lines.1 _ c8).1
    have hrest : ∀ x, jw ≤ x → x < i → W.pc t x ∉ mmaLs ∧ W.pc t x ≠ 2066 := fun x x1 x2 => by
      have e := m9 x x1 x2.le
      have key : ∀ x ∈ mulL, x.2.2 = 0 → ∀ z ∈ mmaLs, z < x.1 → 2235 ≤ x.1 ∧ z < 2234 := by decide +kernel
      exact ⟨fun hc => by have := key _ hx rfl _ hc (by simp only; omega); simp only at this; omega, by omega⟩
    have hall : ∀ m, i' < m → m < i → W.pc t m ∉ mmaLs := fun m b1 b2 hm => by
      by_cases h1 : m < jw
      · have := List.all_eq_true.1 c6 _ hm
        rw [c7 m b1 h1] at this; cases this
      · exact (hrest m (by omega) b2).1 hm
    refine ⟨i', δ', 3, by omega, c8, ?_, ?_, hall⟩
    · rw [← m1]
      refine (cnt_same (by omega) fun x x1 x2 hc => ?_).symm
      rw [hK] at hc
      rcases Nat.lt_or_eq_of_le x1 with x3 | rfl
      · by_cases h1 : x < jw
        · have := c7 x x3 h1; rw [show W.pc t x = 2066 from hc, c3] at this; cases this
        · exact (hrest x (by omega) x2).2 hc
      · exact (by decide : 2066 ∉ mmaLs) (by rw [← show W.pc t i' = 2066 from hc]; exact c9)
    · have := step_between c1.le (D := D) ⟨c4, c5⟩ ⟨h6, hrk⟩ c9 c7 c1
      omega
  have hjl : jw - 1 < (W.runs t).length := by omega
  have hpre : ∀ p, W.pc t jw = p + 1 → headOf (p + 1) ≤ p → p + 1 < len → 1 ≤ jw ∧ W.pc t (jw - 1) = p := fun p e e1 e2 => by
    obtain ⟨e3, e4⟩ := T.stretch (i := jw) (by omega) e e2
    exact ⟨by omega, by have := e4 1 (by omega); exact this⟩
  have rest := fun {m : Nat} (h1 : m < (W.runs t).length) (h2 : m ≤ i) => no_rest (W := W) h1 (hp.mono h2)
  have past := fun {m : Nat} (h1 : m ≤ i) => hp.mono h1
  rcases m4 with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · -- the turn before
    obtain ⟨e1, e2⟩ := hpre 2134 m7 (by decide +kernel) (by decide +kernel)
    obtain ⟨a, b1, b2, b3, b4, b5⟩ := came_back [(2130, 2135), (2294, 2331)] hjl.le e2 (by decide +kernel) (by decide +kernel : headOf 2134 = 2130) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    have b3 := (by decide +kernel : ∀ p ∈ predT 2130, p = 2129 ∨ p = 2330) _ b3
    rcases b3 with b3 | b3
    · -- the round's start
      exfalso
      have s1 := at_edge preL_ok (t := t) b2 (past (by omega)) (by rw [b3]; decide)
      have s2 : stp W t jw = stp W t a := by
        unfold stp; rw [h6, hrk]
        have : ∀ y, a ≤ y → y ≤ jw → cntL (stLs 6 0) (W.st t) y = cntL (stLs 6 0) (W.st t) a := by
          intro y
          induction y with
          | zero => intro h1 _; rw [show a = 0 by omega]
          | succ y ih =>
            intro h1 h2
            rcases Nat.lt_or_eq_of_le h1 with h3 | h3
            swap
            · rw [h3]
            simp only [cntL]
            rw [ih (by omega) (by omega), ite_eq_right, Nat.add_zero]
            intro hm
            have hm : W.pc t y = 2135 ∨ W.pc t y = 2234 := by simpa [stLs] using hm
            rcases Nat.lt_or_eq_of_le (show a ≤ y by omega) with h4 | rfl
            · have := b5 y h4 (by omega)
              rcases hm with e | e <;> rw [e] at this <;> revert this <;> decide
            · omega
        exact this jw (by omega) le_rfl
      have s3 : W.rnd t a = n + 1 := by
        rw [← m1]
        refine (cnt_same (by omega) fun x x1 x2 hc => ?_).symm
        rw [hK] at hc
        change W.pc t x = 2066 at hc
        by_cases h1 : x < jw
        · rcases Nat.lt_or_eq_of_le x1 with x3 | rfl
          · have := b5 x x3 (by omega); rw [hc] at this; revert this; decide
          · omega
        · have := m9 x (by omega) x2.le; omega
      exact h ⟨by omega, rfl⟩
    · obtain ⟨a', c1, c2, c3, c4, c5⟩ := came_back [(2130, 2135), (2294, 2331)] b2.le b3 (by decide +kernel) (by decide +kernel : headOf 2330 = 2319) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      have c3 := (by decide +kernel : ∀ p ∈ predT 2319, p = 2308 ∨ p = 2316 ∨ p = 2318) _ c3
      have : ∃ a'', a'' + 1 ≤ a' ∧ a'' < (W.runs t).length ∧ W.pc t a'' ∈ predT 2307 ∧ W.pc t (a'' + 1) = 2307 ∧ ∀ x, a'' < x → x ≤ a' → within [(2130, 2135), (2294, 2331)] (W.pc t x) = true := by
        rcases c3 with c3 | c3 | c3
        · exact came_back _ c2.le c3 (by decide +kernel) (by decide +kernel : headOf 2308 = 2307) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
        · exact came_back _ c2.le c3 (by decide +kernel) (by decide +kernel : headOf 2316 = 2307) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
        · exact came_back _ c2.le c3 (by decide +kernel) (by decide +kernel : headOf 2318 = 2307) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      obtain ⟨a'', f1, f2, f3, f4, f5⟩ := this
      have f3 := (by decide +kernel : ∀ p ∈ predT 2307, p = 2303 ∨ p = 2306) _ f3
      have : ∃ i', i' + 1 ≤ a'' ∧ i' < (W.runs t).length ∧ W.pc t i' ∈ predT 2294 ∧ W.pc t (i' + 1) = 2294 ∧ ∀ x, i' < x → x ≤ a'' → within [(2130, 2135), (2294, 2331)] (W.pc t x) = true := by
        rcases f3 with f3 | f3
        · exact came_back _ f2.le f3 (by decide +kernel) (by decide +kernel : headOf 2303 = 2294) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
        · exact came_back _ f2.le f3 (by decide +kernel) (by decide +kernel : headOf 2306 = 2294) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      obtain ⟨i', g1, g2, g3, g4, g5⟩ := this
      have g6 := passes (show (2239, 2294) ∈ turnsAt by decide) hled g2 (past (by omega)) g4 g3
      refine ⟨i', [(2130, 2135), (2294, 2331)], by omega, .inr g6, ⟨by decide, by decide, by decide, by decide⟩, fun x x1 x2 => ?_⟩
      by_cases z1 : x ≤ a''
      · exact g5 x x1 z1
      by_cases z2 : x ≤ a'
      · exact f5 x (by omega) z2
      by_cases z3 : x ≤ a
      · exact c5 x (by omega) z3
      · exact b5 x (by omega) (by omega)
  · -- the turn's first step
    obtain ⟨e1, e2⟩ := hpre 2233 m7 (by decide +kernel) (by decide +kernel)
    obtain ⟨a, b1, b2, b3, b4, b5⟩ := came_back [(2197, 2234)] hjl.le e2 (by decide +kernel) (by decide +kernel : headOf 2233 = 2222) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    have b3 := (by decide +kernel : ∀ p ∈ predT 2222, p = 2211 ∨ p = 2219 ∨ p = 2221) _ b3
    have b3 : W.pc t a = 2211 := by
      have := rest b2 (by omega)
      rcases b3 with h | h | h
      · exact h
      · rw [h] at this; cases this
      · rw [h] at this; cases this
    obtain ⟨a', c1, c2, c3, c4, c5⟩ := came_back [(2197, 2234)] b2.le b3 (by decide +kernel) (by decide +kernel : headOf 2211 = 2210) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    have c3 := (by decide +kernel : ∀ p ∈ predT 2210, p = 2206 ∨ p = 2209) _ c3
    have : ∃ i', i' + 1 ≤ a' ∧ i' < (W.runs t).length ∧ W.pc t i' ∈ predT 2197 ∧ W.pc t (i' + 1) = 2197 ∧ ∀ x, i' < x → x ≤ a' → within [(2197, 2234)] (W.pc t x) = true := by
      rcases c3 with f3 | f3
      · exact came_back _ c2.le f3 (by decide +kernel) (by decide +kernel : headOf 2206 = 2197) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      · exact came_back _ c2.le f3 (by decide +kernel) (by decide +kernel : headOf 2209 = 2197) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    obtain ⟨i', g1, g2, g3, g4, g5⟩ := this
    have g6 := passes (show (2140, 2197) ∈ turnsAt by decide) hled g2 (past (by omega)) g4 g3
    refine ⟨i', [(2197, 2234)], by omega, .inl g6, ⟨by decide, by decide, by decide, by decide⟩, fun x x1 x2 => ?_⟩
    by_cases z1 : x ≤ a'
    · exact g5 x x1 z1
    by_cases z2 : x ≤ a
    · exact c5 x (by omega) z2
    · exact b5 x (by omega) (by omega)
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.prev_mul
