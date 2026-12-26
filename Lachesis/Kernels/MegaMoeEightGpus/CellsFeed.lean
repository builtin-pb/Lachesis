import Kernels.MegaMoeEightGpus.CellsFeedT

/-! # Each read of a cell has its write before it -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t u : Thread k} {i i1 i2 j n n' c x y r r' : Nat} {a b e e' i0 : W.E}

/-- A product stands in one piece behind its step's copies of scales. -/
theorem mma_block : ∀ p ∈ mmaLs, ∃ B ∈ [2201, 2300], headOf p ≤ B ∧ B + 15 < p ∧ ∀ j < p - B, ¬(B + j = 2181 ∨ B + j = 2280) := by decide +kernel
/-- The products' lines, and before each the one of the product before it. -/
def mmaPrev : List (Nat × Nat) := [(2223, 2339), (2230, 2223), (2236, 2230), (2242, 2236), (2321, 2242), (2327, 2321), (2333, 2327), (2339, 2333)]
theorem prev_lines : ∀ p ∈ mmaLs, p = 2223 ∨ p = 2321 ∨ ∃ p' ∈ mmaLs, p' < p ∧ headOf p ≤ p' ∧ (p < 2281 ∨ 2280 < p') ∧ (p, p') ∈ mmaPrev ∧ (p ≠ 2223 ∧ p ≠ 2321) ∧ ∀ q ∈ mmaLs, ¬(p' < q ∧ q < p) := by decide +kernel

namespace World
/-- Every election of its warp gives the lane that does the matrix unit's work. -/
theorem solo_elect (TN : Sums W) (NC : Counted W.X) (hi : i < (W.runs t).length) (hp : W.Past t i) (h : W.pc t i ∈ matLs ++ [2364]) (hj : j < (W.runs t).length) (hq : W.Past t (j + 1)) {K : Nat} (hK : W.pc t j = K) {z q : Nat} {m : Src Nat} (hl : line K = (none, .elect z q m)) (hzq : z ≠ q) : W.ρ t (j + 1) (ans K 0) = ln t := by
  have hr := List.getElem?_eq_getElem hj
  have h8 := (W.way t).gave (i := j) hj (k := 0) (r := z) (by rw [show (W.st t j).pc = K from hK, hl]; rfl) (by decide)
  rw [show (W.st t j).pc = K from hK, (Epi.elect_both hr (W.fine_all TN NC hr (hq j (Nat.lt_succ_self j))) (by rw [hK]; exact hl) hzq).1] at h8
  exact h8.trans (solo_lane hi hp h)

/-- Within a turn a thread's lines go up. -/
theorem up (h12 : i1 < i2) (h2 : i2 < (W.runs t).length) (hin : ∀ m, i1 ≤ m → m ≤ i2 → 2176 ≤ W.pc t m ∧ W.pc t m < 2377) (hno : ∀ m, i1 < m → m ≤ i2 → W.pc t m ≠ 2176) : ∀ m, i1 < m → m ≤ i2 → W.pc t i1 < W.pc t m := by
  intro m
  induction m with
  | zero => intro h; omega
  | succ m ih =>
    intro m1 m2
    obtain ⟨g1, g2⟩ := hin m (by omega) (by omega)
    obtain ⟨g3, g4⟩ := hin (m + 1) (by omega) m2
    have h3 := List.all_eq_true.1 turn_up (W.pc t m) (List.mem_range'_1.2 ⟨g1, by omega⟩)
    have h4 : W.pc t m < W.pc t (m + 1) := by
      rcases (W.way t).goes (i := m) (by omega) with h7 | ⟨h7, -⟩
      · exact ((W.way t).goes_len (i := m + 1) (by omega) h7).elim
      · have := List.all_eq_true.1 h3 _ h7
        rw [Bool.or_eq_true, Bool.or_eq_true, blt_dec, decide_eq_true_eq, Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at this
        rcases this with (h | ⟨-, h⟩) | h
        · exact h
        · exact absurd h (hno (m + 1) (by omega) m2)
        · exfalso
          have h8 : within [(2176, 2377)] (W.pc t (m + 1)) = true := by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; exact ⟨g3, g4⟩
          rw [show within _ (W.st t (m + 1)).pc = _ from h8] at h; cases h
    rcases Nat.lt_or_eq_of_le (show i1 + 1 ≤ m + 1 by omega) with h5 | h5
    · exact (ih (by omega) (by omega)).trans h4
    · obtain rfl : i1 = m := by omega
      exact h4

/-- The turn's work before: the elected lane has gone through the half that lies behind it. -/
theorem half_back (TN : Sums W) (NC : Counted W.X) {K p : Nat} (hx : (K, p) ∈ [(2186, 2242), (2285, 2339)]) (hi : i < (W.runs t).length) (hp : W.Past t i) (hs : ∃ s < (W.runs t).length, W.Past t s ∧ W.pc t s ∈ matLs ++ [2364]) (h1 : p < W.pc t i) (h2 : W.pc t i < 2377) :
    ∃ i' < i, W.pc t i' = p ∧ ∀ m, i' < m → m ≤ i → p < W.pc t m ∧ W.pc t m < 2377 := by
  have T := W.way t
  obtain ⟨hh, d1, d2, -⟩ := mat_halves
  have hok := List.all_eq_true.1 hh _ hx
  rw [Bool.and_eq_true] at hok
  have hK : domOk K [(K + 1, 2377)] = true ∧ K + 1 < p ∧ 2176 < K := by
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx
    rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨d1, by decide, by decide⟩
    · exact ⟨d2, by decide, by decide⟩
  obtain ⟨hd, hKp, hK2⟩ := hK
  have win : ∀ {a b q : Nat}, within [(a, b)] q = true ↔ a ≤ q ∧ q < b := fun {a b q} => by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]
  obtain ⟨j, hj, hj1, hj2⟩ := T.since_dom hd hi.le (win.2 ⟨by change K + 1 ≤ W.pc t i; omega, h2⟩) (by change W.pc t i < 6503; omega)
  have hj1 : W.pc t j = K := hj1
  obtain ⟨s, hs1, hs3, hs2⟩ := hs
  obtain ⟨z, q, -, m0, -, hl, -, hzq, -⟩ := sole_lines hok.1
  have h3 := solo_elect TN NC hs1 hs3 hs2 (show j < _ by omega) (hp.mono hj) hj1 hl hzq
  have h4 := goes_on hok.1 hok.2 hi h1.le hj1 hj.le (W.clean (hp.mono hj)) h3 hKp
  obtain ⟨h5, h6⟩ := h4 (p - K) le_rfl
  have h6 : W.pc t (j + (p - K)) = p := by omega
  have h7 : j + (p - K) < i := by
    rcases Nat.lt_or_eq_of_le h5 with h | h
    · exact h
    · rw [h] at h6; omega
  have rng : ∀ m, j < m → m ≤ i → K + 1 ≤ W.pc t m ∧ W.pc t m < 2377 := fun m m1 m2 => win.1 (hj2 m m1 m2)
  refine ⟨_, h7, h6, fun m m1 m2 => ?_⟩
  have := up h7 hi (fun m m1 m2 => by have := rng m (by omega) m2; omega) (fun m m1 m2 => by have := rng m (by omega) m2; omega) m m1 m2
  have := rng m (by omega) m2
  omega

theorem stp_same (h : i1 ≤ i2) (h1 : wp t = 6) (h2 : rk t = 0) (hno : ∀ m, i1 ≤ m → m < i2 → W.pc t m ≠ 2181 ∧ W.pc t m ≠ 2280) : stp W t i2 = stp W t i1 := by
  induction i2 with
  | zero => rw [show i1 = 0 by omega]
  | succ m ih =>
    rcases Nat.lt_or_eq_of_le h with h3 | h3
    · rw [← ih (by omega) fun q q1 q2 => hno q q1 (by omega)]
      unfold stp; rw [h1, h2]; simp only [cntL]
      rw [ite_eq_right fun h4 => ?_, Nat.add_zero]
      have := hno m (by omega) (by omega)
      have h4 : W.pc t m = 2181 ∨ W.pc t m = 2280 := by simpa [stLs] using h4
      omega
    · rw [h3]

/-- **The product before**: of one round, and none between. -/
theorem prev_prod (TN : Sums W) (NC : Counted W.X) (hi : i < (W.runs t).length) (hp : W.Past t i) (h : W.pc t i ∈ mmaLs) (h0 : W.pc t i = 2223 → W.ρ t i 129441 ≠ 0) :
    ∃ i' < i, W.pc t i' ∈ mmaLs ∧ W.rnd t i' = W.rnd t i ∧ (∀ j, i' < j → j < i → W.pc t j ∉ mmaLs) ∧ (W.pc t i, W.pc t i') ∈ mmaPrev ∧ stp W t i = stp W t i' + if W.pc t i = 2223 ∨ W.pc t i = 2321 then 1 else 0 := by
  have T := W.way t
  have hsolo : W.pc t i ∈ matLs ++ [2364] := List.mem_append_left _ (List.mem_append_left _ h)
  obtain ⟨w6, hrk⟩ := solo_role hi hp hsolo
  have hl : (lp t).K = 2099 := by unfold lp lpOf; rw [w6, hrk]; rfl
  -- a piece of the turn has no wait for a task
  have same : ∀ {i'}, i' ≤ i → (∀ m, i' ≤ m → m < i → 2176 ≤ W.pc t m) → W.rnd t i' = W.rnd t i := fun h1 h2 => (cnt_idle h1 fun m m1 m2 h3 => by
    have := h2 m m1 m2; rw [hl] at h3; change W.pc t m = 2099 at h3; omega).symm
  have strt : ∀ {p'}, p' ∈ mmaLs → p' < W.pc t i → headOf (W.pc t i) ≤ p' → (W.pc t i < 2281 ∨ 2280 < p') → (W.pc t i, p') ∈ mmaPrev → (W.pc t i ≠ 2223 ∧ W.pc t i ≠ 2321) → (∀ q ∈ mmaLs, ¬(p' < q ∧ q < W.pc t i)) →
      ∃ i' < i, W.pc t i' ∈ mmaLs ∧ W.rnd t i' = W.rnd t i ∧ (∀ j, i' < j → j < i → W.pc t j ∉ mmaLs) ∧ (W.pc t i, W.pc t i') ∈ mmaPrev ∧ stp W t i = stp W t i' + if W.pc t i = 2223 ∨ W.pc t i = 2321 then 1 else 0 := fun {p'} h1 h2 h3 h7 h8 h9 h4 => by
    obtain ⟨g1, g2⟩ := T.stretch hi.le rfl (T.pc_lt hi)
    have g3 : W.pc t i - p' ≤ i := by have h3 : headOf (W.st t i).pc ≤ p' := h3; change (W.st t i).pc - p' ≤ i; omega
    have g4 : ∀ m, i - (W.pc t i - p') ≤ m → m ≤ i → W.pc t m = p' + (m - (i - (W.pc t i - p'))) := fun m m1 m2 => by
      have := g2 (i - m) (by have h3 : headOf (W.st t i).pc ≤ p' := h3; change i - ((W.st t i).pc - p') ≤ m at m1; omega)
      rw [show i - (i - m) = m by omega, show (W.st t i).pc = W.pc t i from rfl] at this
      change W.pc t m = _ at this
      rw [this]; omega
    have h5 : 2223 ≤ p' := (by decide : ∀ p ∈ mmaLs, 2223 ≤ p) _ h1
    refine ⟨i - (W.pc t i - p'), by omega, by rw [g4 _ le_rfl (by omega), Nat.sub_self, Nat.add_zero]; exact h1, same (by omega) fun m m1 m2 => by rw [g4 m m1 m2.le]; omega, fun j j1 j2 h6 => ?_, by rw [g4 _ le_rfl (by omega), Nat.sub_self, Nat.add_zero]; exact h8, ?_⟩
    · have := g4 j j1.le j2.le
      exact h4 _ h6 (by omega)
    · rw [ite_eq_right (by omega), Nat.add_zero]
      exact stp_same (by omega) w6 hrk fun m m1 m2 => by have := g4 m m1 m2.le; omega
  have hc : W.pc t i = 2223 ∨ W.pc t i = 2321 ∨ ∃ p' ∈ mmaLs, p' < W.pc t i ∧ headOf (W.pc t i) ≤ p' ∧ (W.pc t i < 2281 ∨ 2280 < p') ∧ (W.pc t i, p') ∈ mmaPrev ∧ (W.pc t i ≠ 2223 ∧ W.pc t i ≠ 2321) ∧ ∀ q ∈ mmaLs, ¬(p' < q ∧ q < W.pc t i) := prev_lines _ h
  obtain ⟨_, _, w, -, -, -, -, -, -, hw, w1, w2, w3, w4, w5⟩ := mat_step hi hp (List.mem_append_left _ h)
  rcases hc with hc | hc | ⟨p', h1, h2, h3, h4, h5, h6, h7⟩
  · -- the turn before
    obtain ⟨-, -, -, d3, d4, d5⟩ := mat_halves
    have win : ∀ {a b q : Nat}, within [(a, b)] q = true ↔ a ≤ q ∧ q < b := fun {a b q} => by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]
    obtain ⟨j0, hj, hj1, hj2⟩ := T.since_dom d3 hi.le (win.2 ⟨by change 2177 ≤ W.pc t i; omega, by change W.pc t i < 2377; omega⟩) (by change W.pc t i < 6503; omega)
    have hj1 : W.pc t j0 = 2176 := hj1
    obtain ⟨m, rfl⟩ : ∃ m, j0 = m + 1 := by
      cases j0 with
      | zero => exfalso; have := T.pc0.symm.trans hj1; have := (W.set.text t).cases; omega
      | succ m => exact ⟨m, rfl⟩
    have hm := came_from W (show m < _ by omega) hj1 (by decide) (by decide) d5
    have hpm : W.pc t m = 2376 := by
      have h5 := List.all_eq_true.1 step_new _ hm
      rw [Bool.or_eq_true, Nat.beq_eq] at h5
      refine h5.resolve_right fun h5 => h0 hc ?_
      have h6 := T.set (i := m) (by omega) rfl hj1 h5 rfl
      rw [← show W.ρ t (m + 1) 129441 = 0 from h6]
      exact T.same (H := 2176) (by decide +kernel) (by decide) hj.le hi.le fun q q1 q2 h7 => by
        have := (win.1 (hj2 q q1 q2)).1; rw [h7] at this; omega
    have rng : ∀ q, m + 1 < q → q ≤ i → 2177 ≤ W.pc t q ∧ W.pc t q < 2377 := fun q q1 q2 => win.1 (hj2 q q1 q2)
    obtain ⟨i', g1, g2, g3⟩ := half_back TN NC (K := 2285) (p := 2339) (i := m) (by decide) (by omega) (hp.mono (by omega)) ⟨i, hi, hp, hsolo⟩ (by omega) (by omega)
    obtain rfl : w = 2181 := by omega
    obtain ⟨jw, hjw⟩ : ∃ jw, jw = i - (W.pc t i - 2181) := ⟨_, rfl⟩
    rw [← hjw] at w3 w4 w5
    have hjm : m + 1 < jw := by
      by_contra hcon
      have := w5 (m + 1) (by omega) hj.le
      omega
    refine ⟨i', by omega, by rw [g2]; decide, same (by omega) fun q m1 m2 => ?_, fun j j1 j2 h6 => ?_, by rw [hc, g2]; decide, ?_⟩
    rotate_right
    · rw [ite_eq_left (.inl hc), w4]
      refine congrArg (· + 1) (stp_same (by omega) w6 hrk fun q q1 q2 => ?_)
      rcases Nat.lt_or_ge (m + 1) q with h | h
      · have := up (W := W) (t := t) q2 (by omega) (fun m m1 m2 => by have := rng m (by omega) (by omega); omega) (fun m m1 m2 => by have := rng m (by omega) (by omega); omega) jw q2 le_rfl
        omega
      · rcases Nat.lt_or_eq_of_le h with h | h
        · rcases Nat.lt_or_eq_of_le q1 with h' | h'
          · have := g3 q h' (by omega); omega
          · rw [← h', g2]; decide
        · rw [h, hj1]; decide
    · rcases Nat.lt_or_ge (m + 1) q with h | h
      · have := rng q h m2.le; omega
      · rcases Nat.lt_or_eq_of_le h with h | h
        · rcases Nat.lt_or_eq_of_le m1 with h' | h'
          · have := g3 q h' (by omega); omega
          · rw [← h', g2]; omega
        · rw [h, hj1]
    · rcases Nat.lt_or_ge (m + 1) j with h | h
      · have a1 := rng j h j2.le
        have a2 := up j2 hi (fun m m1 m2 => by have := rng m (by omega) m2; omega) (fun m m1 m2 => by have := rng m (by omega) m2; omega) i j2 le_rfl
        have := (by decide : ∀ q ∈ mmaLs, 2223 ≤ q) _ h6
        omega
      · rcases Nat.lt_or_eq_of_le h with h | h
        · have := g3 j j1 (by omega)
          have := (by decide : ∀ q ∈ mmaLs, q ≤ 2339) _ h6
          omega
        · rw [h, hj1] at h6; exact absurd h6 (by decide)
  · obtain ⟨i', g1, g2, g3⟩ := half_back TN NC (K := 2186) (p := 2242) (by decide) hi hp ⟨i, hi, hp, hsolo⟩ (by omega) (by omega)
    obtain rfl : w = 2280 := by omega
    obtain ⟨jw, hjw⟩ : ∃ jw, jw = i - (W.pc t i - 2280) := ⟨_, rfl⟩
    rw [← hjw] at w3 w4 w5
    have hjm : i' < jw := by
      by_contra hcon
      have := w5 i' (by omega) g1.le
      omega
    refine ⟨i', g1, by rw [g2]; decide, same g1.le fun m m1 m2 => ?_, fun j j1 j2 h6 => ?_, by rw [hc, g2]; decide, ?_⟩
    rotate_right
    · rw [ite_eq_left (.inr hc), w4]
      refine congrArg (· + 1) (stp_same hjm.le w6 hrk fun q q1 q2 => ?_)
      rcases Nat.lt_or_eq_of_le q1 with h' | h'
      · have := g3 q h' (by omega)
        have := up (W := W) (t := t) q2 (by omega) (fun m m1 m2 => by have := g3 m (by omega) (by omega); omega) (fun m m1 m2 => by have := g3 m (by omega) (by omega); omega) jw q2 le_rfl
        omega
      · rw [← h', g2]; decide
    · rcases Nat.lt_or_eq_of_le m1 with h | h
      · have := g3 m h m2.le; omega
      · rw [← h, g2]; omega
    · have a1 := g3 j j1 j2.le
      have a2 := up j2 hi (fun m m1 m2 => by have := g3 m (by omega) m2; omega) (fun m m1 m2 => by have := g3 m (by omega) m2; omega) i j2 le_rfl
      have := (by decide : ∀ q ∈ mmaLs, ¬(2242 < q ∧ q < 2321)) _ h6
      omega
  · exact strt h1 h2 h3 h4 h5 h6 h7

/-- A product's write is there once its record is done. -/
theorem prod_there (hx' : k.prog.Executes W.X.all W.H) (TN : Sums W) (NC : Counted W.X) (hi : i < (W.runs t).length) (hp : W.Past t (i + 1)) (h : W.pc t i ∈ mmaLs) (hn : W.rnd t i = n + 1) (hP : W.Posted t.1 n 5 r) (hc : ld t.1 = ld c) :
    ∃ (e i0 : W.E) (b : Access Loc W.E .unit) (m : Nat), W.H.ev e = .unit i0 b ∧ W.H.ev i0 = .own t (t, i) 0 (.issue (.mma (192 * (n % 2)) (256, r16 r))) ∧ b.op = .write .weak m ∧ ∀ l, l ∈ b.fp ↔ AccOf k c n (r16 r) l := by
  have hd : W.Done t i := hp i (Nat.lt_succ_self i)
  obtain ⟨rc, hr⟩ : ∃ rc, (W.runs t)[i]? = some rc := ⟨_, List.getElem?_eq_getElem hi⟩
  have hv : Valid (env k t) (W.st t i) rc (W.st t (i + 1)) := by
    rcases (W.nx hr).next with h | h
    · exact h
    · have := W.fine_all TN NC hr hd; rw [h.fail] at this; cases this
  obtain ⟨-, -, n', r', U, g1, g2, g5, -, -, g3, g4⟩ := prod_at TN hr (hp.mono (Nat.le_succ i)) hv h
  obtain rfl : n' = n := by omega
  obtain rfl := posted_eq TN hP g2
  have hc2 : ld t.1 + (c - ld t.1) = c := by rw [hc]; unfold ld; omega
  have hh : c - ld t.1 < 2 := by rw [hc]; unfold ld; omega
  have gu := g4 _ hh
  rw [hc2] at gu
  subst g3
  obtain ⟨D, v, m1, m2⟩ := gu.w
  obtain ⟨e, i0, b, k1, k2, k3, -, k5, -⟩ := unit_there hx' hr (v0 := c - ld t.1) (x := .issue (.mma (192 * (n' % 2)) (256, r16 r))) (by simp only [List.getElem?_cons_zero, Option.bind_some, List.getElem?_map, List.getElem?_range hh, Option.map_some]) (un := U (c - ld t.1)) (by rw [List.getElem?_map, List.getElem?_range hh]; rfl) m1
  exact ⟨e, i0, b, v, k1, k2, k5 _ _ rfl, by rw [k3]; exact m2⟩
/-- And a copy's. -/
theorem copy_there (hx' : k.prog.Executes W.X.all W.H) (TN : Sums W) (NC : Counted W.X) (hi : i < (W.runs t).length) (hp : W.Past t (i + 1)) (h : W.pc t i ∈ cpLs) (hn : W.rnd t i = n + 1) (hP : W.Posted t.1 n 5 r) (hc : ld t.1 = ld c) (hx : x < 128) :
    ∃ (e i0 q0 : W.E), W.H.ev e = .unit i0 ⟨cpCells k c (x / 32) (cpCol (W.pc t i) r), .copy q0⟩ ∧ W.H.ev i0 = .own t (t, i) 0 (.issue (.tcCp true)) := by
  have hd : W.Done t i := hp i (Nat.lt_succ_self i)
  obtain ⟨rc, hr⟩ : ∃ rc, (W.runs t)[i]? = some rc := ⟨_, List.getElem?_eq_getElem hi⟩
  have hv : Valid (env k t) (W.st t i) rc (W.st t (i + 1)) := by
    rcases (W.nx hr).next with h | h
    · exact h
    · have := W.fine_all TN NC hr hd; rw [h.fail] at this; cases this
  obtain ⟨-, -, n', r', w, q, tq, L, f, g1, g2, -, -, -, -, -, -, -, g3, -⟩ := cp_at TN hr (hp.mono (Nat.le_succ i)) hv h
  obtain rfl : n' = n := by omega
  obtain rfl := posted_eq TN hP g2
  have hu : 4 * (c - ld t.1) + x / 32 < 8 := by rw [hc]; unfold ld; omega
  have hc2 : ld t.1 + (4 * (c - ld t.1) + x / 32) / 4 = c ∧ (4 * (c - ld t.1) + x / 32) % 4 = x / 32 := by rw [hc]; unfold ld; omega
  generalize 4 * (c - ld t.1) + x / 32 = v0 at hu hc2
  subst g3
  obtain ⟨e, i0, b, k1, k2, k3, -, -, k5⟩ := unit_there hx' hr (v0 := v0) (x := .issue (.tcCp true)) (by simp only [List.getElem?_cons_zero, Option.bind_some, List.getElem?_map, List.getElem?_range hu, Option.map_some]) (un := _) (by rw [List.getElem?_map, List.getElem?_range hu]; rfl) (.tail _ (.head _))
  obtain ⟨q', k5⟩ := k5 _ rfl
  obtain ⟨fp, op⟩ := b
  obtain rfl : fp = _ := k3
  obtain rfl : op = _ := k5
  rw [hc2.1, hc2.2] at k1
  exact ⟨e, i0, q', k1, k2⟩

/-- **The write of a load**: the round's last product, of all of the accumulator's cells. -/
theorem load_src (hx' : k.prog.Executes W.X.all W.H) (TN : Sums W) (NC : Counted W.X) {v : Val} (h : W.H.ev e = .unit i0 ⟨[k.own (.cell c x y)], .read .weak (.feed .tmem) v⟩) (h0 : W.H.ev i0 = .own t (t, i) 0 (.issue .tcLd)) (hc : t.1.val = c) (hw : 8 ≤ wp t) (hpc : W.pc t i ∈ tcL) (hn : W.rnd t i = n + 1) (hP : W.Posted c n 5 r) (hy : AccOf k c n (r16 r) (k.own (.cell c x y))) :
    ∃ (u : Thread k) (i' : Nat) (a i1 : W.E) (b : Access Loc W.E .unit) (m : Nat), ld u.1 = ld c ∧ i' < (W.runs u).length ∧ W.pc u i' = 2339 ∧ stp W u i' = begins W u.1 (n + 1) ∧ W.rnd u i' = n + 1 ∧ W.H.ev i1 = .own u (u, i') 0 (.issue (.mma (192 * (n % 2)) (256, r16 r))) ∧ W.H.ev a = .unit i1 b ∧ b.op = .write .weak m ∧
      (∀ l, l ∈ b.fp ↔ AccOf k c n (r16 r) l) ∧ W.H.BaseCause a e := by
  obtain ⟨jw, q, f, fp, sm, cd, v', a1, a2, a3, a4, a5, a6⟩ := load_open TN NC h0 rfl hpc hw
  obtain ⟨⟨u, iu, sa, ia, h1, h2, h3, h4, h5, h6, h7, h8, -⟩, -⟩ := tfull_heard TN a4 a2 (a3.trans hn) le_rfl rfl
  have hl : (lp u).K = 2099 := by unfold lp lpOf; rw [h8, h6]; rfl
  obtain ⟨i', g1, g2, g3⟩ := half_back TN NC (K := 2285) (p := 2339) (by decide) h1 h2 ⟨iu, h1, h2, by rw [h3]; decide⟩ (by omega) (by omega)
  have rng : ∀ m, i' ≤ m → m < iu → 2339 ≤ W.pc u m := fun m m1 m2 => by
    rcases Nat.lt_or_eq_of_le m1 with h | h
    · have := g3 m h m2.le; omega
    · rw [← h, g2]
  have g4 : W.rnd u iu = W.rnd u i' := cnt_idle g1.le fun m m1 m2 h => by
    have := rng m m1 m2
    rw [hl] at h; change W.pc u m = 2099 at h; omega
  have g4 : W.rnd u i' = n + 1 := g4.symm.trans h4
  have g5 := stp_same (W := W) (t := u) (i1 := i') (i2 := iu) g1.le h8 h6 fun m m1 m2 => by have := rng m m1 m2; exact ⟨by omega, by omega⟩
  have hiu : i' < (W.runs u).length := by omega
  obtain ⟨n2, k1, k2, -⟩ := mat_rows TN h8 h6 hiu.le (h2.mono g1.le) (by rw [g2]; decide)
  obtain rfl : n2 = n := by omega
  have hr : W.ρ u i' 16972 = r := post_pair TN k2 hP (by rw [h7, hc])
  rw [hr] at k2
  obtain ⟨a, i1, b, m, l1, l2, l3, l4⟩ := prod_there (c := c) hx' TN NC hiu (h2.mono g1) (by rw [g2]; decide) g4 k2 (by rw [h7, hc])
  have w : CWork W c x y a i1 u i' n2 (.mma (192 * (n2 % 2)) (256, r16 r)) := ⟨⟨b, l1, (l4 _).2 hy, by rw [l3]; rfl⟩, l2, rfl, by rw [g2]; decide, g4, by rw [h7, hc]⟩
  have := load_work TN NC h h0 hc hw hpc hn w rfl
  rw [ite_eq_left le_rfl] at this
  exact ⟨u, i', a, i1, b, m, by rw [h7, hc], hiu, g2, by omega, g4, l2, l1, l3, l4, this⟩

/-- **The write of an addition**: the product before, of the round. -/
theorem acc_src (hx' : k.prog.Executes W.X.all W.H) (TN : Sums W) (NC : Counted W.X) {b : Access Loc W.E .unit} {v : Val} (w : CWork W c x y e i0 t i n (.mma (192 * (n % 2)) (256, r16 r))) (h : W.H.ev e = .unit i0 b) (hop : b.op = .read .weak (.feed .acc) v) (hpc : W.pc t i ∈ mmaLs) (h0 : W.pc t i = 2223 → W.ρ t i 129441 ≠ 0) (hP : W.Posted t.1 n 5 r) (hy : AccOf k c n (r16 r) (k.own (.cell c x y))) :
    ∃ (i' : Nat) (a i1 : W.E) (b' : Access Loc W.E .unit) (m : Nat), i' < i ∧ W.pc t i' ∈ mmaLs ∧ W.rnd t i' = n + 1 ∧ (∀ j, i' < j → j < i → W.pc t j ∉ mmaLs) ∧ W.H.ev i1 = .own t (t, i') 0 (.issue (.mma (192 * (n % 2)) (256, r16 r))) ∧ W.H.ev a = .unit i1 b' ∧ b'.op = .write .weak m ∧ (∀ l, l ∈ b'.fp ↔ AccOf k c n (r16 r) l) ∧ W.H.BaseCause a e := by
  have hi := in_runs w.issue
  have hp := past_of w.issue
  obtain ⟨i', h1, h2, h3, h4, -⟩ := prev_prod TN NC hi hp hpc h0
  have h3 := h3.trans w.rnd
  obtain ⟨a, i1, b', m, l1, l2, l3, l4⟩ := prod_there (c := c) hx' TN NC (show i' < _ by omega) (hp.mono h1) h2 h3 hP w.pair
  have w' : CWork W c x y a i1 t i' n (.mma (192 * (n % 2)) (256, r16 r)) := ⟨⟨b', l1, (l4 _).2 hy, by rw [l3]; rfl⟩, l2, rfl, List.mem_append_left _ h2, h3, w.pair⟩
  exact ⟨i', a, i1, b', m, h1, h2, h3, h4, l2, l1, l3, l4, (w'.piped w h1 (by simp [Exec.operand?, Exec.acc?, l1, l3, h, hop, Op.operand?, pipes]) nofun).reach⟩

/-- **The write of a scale**: a copy of the step. -/
theorem scale_src (hx' : k.prog.Executes W.X.all W.H) (TN : Sums W) (NC : Counted W.X) {b : Access Loc W.E .unit} {v : Val} (w : CWork W c x y e i0 t i n (.mma (192 * (n % 2)) (256, r16 r))) (h : W.H.ev e = .unit i0 b) (hop : b.op = .read .weak (.feed .tmem) v) (hpc : W.pc t i ∈ mmaLs) (hP : W.Posted t.1 n 5 r) (hin : ∃ a ∈ scA ++ scB (r16 r), x = a / 2 ^ 16 ∧ y = a % 2 ^ 16) (hr : r16 r ≤ 192) (hx : x < 128) :
    ∃ (i' : Nat) (a i1 q0 : W.E), i' < i ∧ W.pc t i' ∈ cpLs ∧ W.rnd t i' = n + 1 ∧ stp W t i' = stp W t i ∧ W.H.ev i1 = .own t (t, i') 0 (.issue (.tcCp true)) ∧ W.H.ev a = .unit i1 ⟨cpCells k c (x / 32) (cpCol (W.pc t i') r), .copy q0⟩ ∧ cpCol (W.pc t i') r ≤ y ∧ y < cpCol (W.pc t i') r + 4 ∧ W.H.BaseCause a e := by
  have T := W.way t
  have hi := in_runs w.issue
  have hp := past_of w.issue
  obtain ⟨w6, hrk⟩ := solo_role hi hp (List.mem_append_left _ w.pc)
  have hl : (lp t).K = 2099 := by unfold lp lpOf; rw [w6, hrk]; rfl
  obtain ⟨B, hB, b1, b2, b3⟩ := mma_block _ hpc
  -- which of the three copies
  obtain ⟨δ, hδ, d1, d2, d3⟩ : ∃ δ ≤ 15, B + δ ∈ cpLs ∧ cpCol (B + δ) r ≤ y ∧ y < cpCol (B + δ) r + 4 := by
    have hc : ∀ B ∈ [2201, 2300], B ∈ cpLs ∧ B + 6 ∈ cpLs ∧ B + 15 ∈ cpLs ∧ cpCol B r = 384 ∧ cpCol (B + 6) r = (if 128 < r16 r then 388 else 384) ∧ cpCol (B + 15) r = 392 := by
      intro B hB
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
      rcases hB with rfl | rfl <;> exact ⟨by decide, by decide, by decide, rfl, rfl, rfl⟩
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hc B hB
    obtain ⟨a, ha, hx', hy'⟩ := hin
    rcases List.mem_append.1 ha with ha | ha
    · have := (scA_at a ha).2
      refine ⟨15, le_rfl, c3, ?_, ?_⟩ <;> rw [c6] <;> omega
    · obtain ⟨h1, h2, h3⟩ := scB_at a (scB_sub hr a ha)
      by_cases h4 : y < 388
      · refine ⟨0, by decide, c1, ?_, ?_⟩ <;> rw [show B + 0 = B from rfl, c4] <;> omega
      · have h5 : 128 < r16 r := by
          obtain ⟨p, p1, p2⟩ := List.mem_flatMap.1 ha
          obtain ⟨j, p3, rfl⟩ := List.mem_map.1 p2
          have p1 := List.mem_range.1 p1
          have p3 := List.mem_range.1 p3
          have e : tmemAt 384 (32 * p + j % 32) (j / 32) = 2 ^ 16 * (32 * p + j % 32) + (384 + j / 32) := by unfold tmemAt; omega
          have e2 : (2 ^ 16 * (32 * p + j % 32) + (384 + j / 32)) % 2 ^ 16 = 384 + j / 32 := by omega
          rw [e, e2] at hy'
          omega
        refine ⟨6, by decide, c2, ?_, ?_⟩ <;> rw [c5, ite_eq_left h5] <;> omega
  obtain ⟨g1, g2⟩ := T.stretch hi.le rfl (T.pc_lt hi)
  have b1' : headOf (W.st t i).pc ≤ B := b1
  have hpe : (W.st t i).pc = W.pc t i := rfl
  have g4 : ∀ m, i - (W.pc t i - B) ≤ m → m ≤ i → W.pc t m = B + (m - (i - (W.pc t i - B))) := fun m m1 m2 => by
    have := g2 (i - m) (by omega)
    rw [show i - (i - m) = m by omega, hpe] at this
    change W.pc t m = _ at this
    rw [this]; omega
  have hi' : i - (W.pc t i - B) + δ < i := by omega
  have k0 := g4 (i - (W.pc t i - B) + δ) (by omega) hi'.le
  rw [show i - (W.pc t i - B) + δ - (i - (W.pc t i - B)) = δ by omega] at k0
  have k1 : W.rnd t i = W.rnd t (i - (W.pc t i - B) + δ) := cnt_idle hi'.le fun m m1 m2 h => by
    have := g4 m (by omega) m2.le
    rw [hl] at h; change W.pc t m = 2099 at h
    have : 2201 ≤ B := (by decide : ∀ B ∈ [2201, 2300], 2201 ≤ B) _ hB
    omega
  have k2 := stp_same (W := W) (t := t) hi'.le w6 hrk fun m m1 m2 => by
    have h := g4 m (by omega) m2.le
    exact ⟨fun (h3 : W.pc t m = 2181) => b3 (m - (i - (W.pc t i - B))) (by omega) (.inl (by omega)), fun (h3 : W.pc t m = 2280) => b3 (m - (i - (W.pc t i - B))) (by omega) (.inr (by omega))⟩
  obtain ⟨a, i1, q0, l1, l2⟩ := copy_there (c := c) (x := x) hx' TN NC (show i - (W.pc t i - B) + δ < _ by omega) (hp.mono hi') (by rw [k0]; exact d1) (k1.symm.trans w.rnd) hP w.pair hx
  have hy2 : cpCol (W.pc t (i - (W.pc t i - B) + δ)) r ≤ y ∧ y < cpCol (W.pc t (i - (W.pc t i - B) + δ)) r + 4 := by rw [k0]; exact ⟨d2, d3⟩
  have hin2 : k.own (.cell c x y) ∈ cpCells k c (x / 32) (cpCol (W.pc t (i - (W.pc t i - B) + δ)) r) := in_cp (by omega) (by omega)
  have w' : CWork W c x y a i1 t (i - (W.pc t i - B) + δ) n (.tcCp true) := ⟨⟨_, l1, hin2, rfl⟩, l2, rfl, List.mem_append_right _ (by rw [k0]; exact d1), k1.symm.trans w.rnd, w.pair⟩
  exact ⟨_, a, i1, q0, hi', by rw [k0]; exact d1, k1.symm.trans w.rnd, k2.symm, l2, l1, hy2.1, hy2.2, (w'.piped w hi' (by simp [Exec.operand?, Exec.acc?, l1, h, hop, Op.operand?, pipes]) fun _ => ⟨_, w'.of.2.2.1, w.of.2.2.1⟩).reach⟩
end World
end Lachesis.MegaMoeEightGpus
