import Kernels.MegaMoe.EpiZ
import Kernels.MegaMoe.CellsV

/-! # Lanes in one task of the epilogue go one way and as many rounds -/

namespace Lachesis.MegaMoe.Epi
open Lachesis.MegaMoe Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat} {t : Thread k}

/-- The lines of a task from the branch by its kind to the block's last barrier in it. -/
def full1 : List (Nat × Nat) := [(2960, 4904)]
def full2 : List (Nat × Nat) := [(4924, 5394)]
theorem fulls : domOk 2959 full1 = true ∧ domOk 2959 full2 = true := by decide +kernel
theorem mem_full {q : Nat} : (within full1 q = true ↔ 2960 ≤ q ∧ q < 4904) ∧ (within full2 q = true ↔ 4924 ≤ q ∧ q < 5394) := by
  constructor <;> simp only [full1, full2, within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]

/-- Which way a lane went says its task's kind. -/
theorem kind_way {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : 2960 ≤ W.pc t i ∧ W.pc t i < 4904 ∨ 4924 ≤ W.pc t i ∧ W.pc t i < 5394) :
    ∃ n κ, World.rnd W t i = n + 1 ∧ Posted W t.1 n 0 κ ∧ (κ &&& 4294967293 = 1 ↔ W.pc t i < 4904) := by
  have T := W.way t
  obtain ⟨n, u, iu, h1, h2, -, -⟩ := epi_task hi hp (by omega)
  refine ⟨n, _, h1, ⟨u, iu, h2⟩, ?_⟩
  obtain ⟨-, -, -, b1, b2, -⟩ := stops
  obtain ⟨j, hj, hK, hs⟩ : ∃ j < i, W.pc t j = 2959 ∧ ∀ m, j < m → m ≤ i → (2960 ≤ W.pc t m ∧ W.pc t m < 4904 ∨ 4924 ≤ W.pc t m ∧ W.pc t m < 5394) ∧ (W.pc t i < 4904 ↔ W.pc t m < 4904) := by
    rcases h with h | h
    · obtain ⟨j, c1, c2, c3⟩ := T.since_dom fulls.1 hi.le (mem_full.1.2 h) (T.pc_lt hi)
      exact ⟨j, c1, c2, fun m c4 c5 => by have : 2960 ≤ W.pc t m ∧ W.pc t m < 4904 := mem_full.1.1 (c3 m c4 c5); omega⟩
    · obtain ⟨j, c1, c2, c3⟩ := T.since_dom fulls.2 hi.le (mem_full.2.2 h) (T.pc_lt hi)
      exact ⟨j, c1, c2, fun m c4 c5 => by have : 4924 ≤ W.pc t m ∧ W.pc t m < 5394 := mem_full.2.1 (c3 m c4 c5); omega⟩
  have hjl : j < (W.runs t).length := by omega
  have e3 : W.ρ t i 23460 = W.ρ t j 23460 := T.hold_ans (K := 2920) (k := 0) (by decide) (by decide) hj.le hi.le fun q h1 h2 h3 => by
    have h3 : W.pc t q = 2920 := h3
    rcases Nat.lt_or_eq_of_le h1 with h1 | rfl
    · have := (hs q h1 h2.le).1; omega
    · rw [hK] at h3; cases h3
  have hb := took_br hjl hK b1 b2
  have hnx := hs (j + 1) (by omega) hj
  rw [e3]
  simp only [Term.eval, op_ne, op_and] at hb
  have hlow : (W.ρ t j 23460 &&& 4294967293) < 2 ^ 32 := lt_of_le_of_lt Nat.and_le_right (by decide)
  constructor
  · intro h3
    rw [hnx.2]
    by_contra hc
    have := hb.1 (by omega)
    rw [h3] at this; exact this (by decide)
  · intro h3
    rw [hnx.2] at h3
    have := hb.2 (by omega)
    by_contra hc
    rw [ite_eq_left (by rw [Nat.mod_eq_of_lt (show (W.ρ t j 23460 &&& 4294967293) % 2 ^ 32 < 2 ^ 32 from Nat.mod_lt _ (by decide)), Nat.mod_eq_of_lt hlow]; exact hc)] at this
    cases this
/-- **In one round the epilogue goes one way.** -/
theorem ways_same {u : Thread k} {i j : Nat} (hi : i < (W.runs t).length) (hj : j < (W.runs u).length) (hp : W.Past t i) (hq : W.Past u j) (hc : ld t.1 = ld u.1) (hr : World.rnd W t i = World.rnd W u j) (h1 : 2960 ≤ W.pc t i ∧ W.pc t i < 4904 ∨ 4924 ≤ W.pc t i ∧ W.pc t i < 5394) (h2 : 2960 ≤ W.pc u j ∧ W.pc u j < 4904 ∨ 4924 ≤ W.pc u j ∧ W.pc u j < 5394) :
    W.pc t i < 4904 ↔ W.pc u j < 4904 := by
  obtain ⟨n, κ, a1, a2, a3⟩ := kind_way hi hp h1
  obtain ⟨n', κ', b1, b2, b3⟩ := kind_way hj hq h2
  obtain rfl : n = n' := by omega
  rw [← a3, ← b3, post_pair a2 b2 hc]

/-! ## The rounds -/

/-- The tests after a round, and before the first: the line; the first row of the next round; how many barriers of the half lie before it in the task; whether the branch is taken where rows are left; the first line of the next round, and the task's end. -/
def testL : List (Nat × Nat × Nat × Bool × Nat × Nat) := [(2979, 0, 0, true, 2985, 4899), (3626, 40, 2, false, 3627, 4899), (4261, 80, 4, false, 4262, 4899), (4946, 0, 0, true, 4952, 5391), (5096, 40, 1, false, 5097, 5391), (5242, 80, 3, false, 5243, 5391)]
def rowT (c : Nat) : Term := bif Nat.beq c 0 then hfT else .binary (.add 32) hfT (.lit c)
def testOk (x : Nat × Nat × Nat × Bool × Nat × Nat) : Bool := match x with
  | (p, c, a, b, H, E) => (match line p with
      | (some (g, true), .bra q) => (if b then Nat.beq q H && !Nat.beq (p + 1) H else Nat.beq (p + 1) H && !Nat.beq q H) && (look (bankAt p) g).any fun t => sameT (strip t) (.binary (.setp (if b then .lt else .ge) 32 false) (rowT c) (.var 23676))
      | _ => false) && decide (tab segT p = some (a : Int)) && domOk H [(H + 1, E)] && decide ((match cutOf H with | some _ => predT H | none => [H - 1]) = [p]) && Nat.ble 2948 p && Nat.blt p 5391 && Nat.ble c 80 &&
      (List.range (E - H)).all fun j => !inB (barLs 2) (H + j) && !Nat.beq (H + j) 2918
theorem tests_ok : (testL.all testOk) = true := by decide +kernel
theorem rowT_eval {ρ : Valuation} {w c : Nat} (hw : ρ 284 = w) (h : 8 ≤ w ∧ w < 16) (hc : c ≤ 80) : (rowT c).eval ρ = 120 * ((w - 8) / 4) + c := by
  unfold rowT
  cases h0 : Nat.beq c 0 with
  | true => rw [Nat.beq_eq] at h0; rw [Bool.cond_true, hfT_eval hw h, h0]; rfl
  | false => simp only [Bool.cond_false, Term.eval, hfT_eval hw h, op_add]; omega

/-- **What a test tells**: a lane that goes on from it to its next round has a row left there; one that leaves has none. -/
theorem test_says (TN : Totals W N) {p c a H E : Nat} {b : Bool} (hx : (p, c, a, b, H, E) ∈ testL) {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hw : 8 ≤ wp t) (hpc : W.pc t i = p) :
    ∃ n r, World.rnd W t i = n + 1 ∧ Posted W t.1 n 5 r ∧ (W.pc t (i + 1) = H ↔ 120 * ((wp t - 8) / 4) + c < r) := by
  have h := List.all_eq_true.1 tests_ok _ hx
  unfold testOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, ble_dec, blt_dec] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  obtain ⟨n, g1, g2, g3, g4, -⟩ := load_rows TN hi hp (by omega) hw
  refine ⟨n, _, g1, g2, ?_⟩
  have hf : W.ρ t i 284 = wp t := (fit hi.le hp (by omega)).1.base 284 rfl
  have hw' : 8 ≤ wp t ∧ wp t < 16 := ⟨hw, W.wp_lt t⟩
  split at h1
  swap
  · cases h1
  rename_i g q hl
  rw [Bool.and_eq_true] at h1
  obtain ⟨h1, h9⟩ := h1
  obtain ⟨t0, h10, h11⟩ := (Option.any_eq_true _ _).1 h9
  have hb := took_br hi hpc hl h10
  rw [← strip_eval, sameT_eq h11] at hb
  have hr := rowT_eval hf hw' h7
  -- the next line is one of the two
  have hnext : W.pc t (i + 1) = q ∨ W.pc t (i + 1) = p + 1 := by
    obtain ⟨v, b1, b2, -⟩ := ((W.way t).nx hi).branch (show line (W.st t i).pc = _ from (congrArg line hpc).trans hl)
    have b2 : W.pc t (i + 1) = if v ≠ 0 then q else p + 1 := by rw [← hpc]; exact b2
    split at b2
    · exact .inl b2
    · exact .inr b2
  cases b with
  | true =>
    simp only [ite_true, Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq] at h1 hb
    obtain ⟨rfl, h12⟩ := h1
    have h12 : p + 1 ≠ q := fun h => by rw [h, Nat.beq_refl] at h12; cases h12
    simp only [Term.eval, hr, op_lt] at hb
    constructor
    · intro h13
      have := hb.1 (by rw [h13]; exact h12.symm)
      split at this
      · rename_i h14; omega
      · exact absurd rfl this
    · intro h13
      by_contra h14
      have := hb.2 h14
      rw [ite_eq_left (by omega)] at this; cases this
  | false =>
    simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq] at h1 hb
    obtain ⟨rfl, h12⟩ := h1
    have h12 : q ≠ p + 1 := fun h => by rw [h, Nat.beq_refl] at h12; cases h12
    simp only [Term.eval, hr, op_ge] at hb
    constructor
    · intro h13
      have := hb.2 (by rw [h13]; exact h12.symm)
      split at this
      · cases this
      · rename_i h14; omega
    · intro h13
      by_contra h14
      have := hb.1 h14
      rw [ite_eq_right (by omega)] at this; exact this rfl

/-- The ways to a task's last barrier: its line and the head of its stretch; the last line of the way out after a test, and the head there; and how many barriers a full task has. -/
def endL : List (Nat × Nat × Nat × Nat × Nat) := [(4903, 4899, 2984, 2980, 6), (5393, 5391, 4951, 4947, 5)]
def endOk (x : Nat × Nat × Nat × Nat × Nat) : Bool := match x with
  | (P, E, X, Y, A) => Nat.beq (headOf P) E && Nat.beq (headOf X) Y && (cutOf E).isSome && (cutOf Y).isSome && Nat.blt E P && Nat.blt Y X && Nat.blt P len && Nat.blt X len && Nat.blt 0 E && Nat.blt 0 Y &&
      ((predT E).all fun p => Nat.beq p X || decide (tab segT p = some (A : Int)) && !inB wgLs p && !inB (barLs 2) p) &&
      ((predT Y).all fun p => testL.any fun y => Nat.beq y.1 p && Nat.beq y.2.2.2.2.2 E && !Nat.beq y.2.2.2.2.1 Y) &&
      ((List.range (P - E)).all fun j => !inB wgLs (E + j) && !inB (barLs 2) (E + j)) && ((List.range (X + 1 - Y)).all fun j => !inB wgLs (Y + j) && !inB (barLs 2) (Y + j))
theorem ends_ok : (endL.all endOk) = true := by decide +kernel
theorem tests_plain : (testL.all fun y => !inB wgLs y.1 && !inB (barLs 2) y.1) = true := by decide

theorem cntL_flat {L : List Nat} {st : Nat → State} {i j : Nat} (h : i ≤ j) (hn : ∀ m, i ≤ m → m < j → (st m).pc ∉ L) : cntL L st j = cntL L st i := by
  induction j, h using Nat.le_induction with
  | base => rfl
  | succ m hm ih => rw [cntL_step, ite_eq_right (hn m hm (Nat.lt_succ_self m)), ih fun q h1 h2 => hn q h1 (by omega)]; rfl

/-- **Who stands at a task's last barrier has come through all rounds, or left them at a test**; no barrier of the half lies in between. -/
theorem came_out {P E X Y A : Nat} (hx : (P, E, X, Y, A) ∈ endL) {i : Nat} (hi : i < (W.runs t).length) (hpc : W.pc t i = P) :
    ∃ e < i, cntL wgLs (W.st t) i = cntL wgLs (W.st t) e ∧ tk W t i = tk W t e ∧ (tab segT (W.pc t e) = some (A : Int) ∨ ∃ y ∈ testL, y.1 = W.pc t e ∧ y.2.2.2.2.2 = E ∧ W.pc t (e + 1) ≠ y.2.2.2.2.1) := by
  have T := W.way t
  have h := List.all_eq_true.1 ends_ok _ hx
  unfold endOk at h
  simp only [Bool.and_eq_true, Nat.beq_eq, blt_dec, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩ := h
  -- a stretch without barriers
  have flat : ∀ {Q H i : Nat}, i ≤ (W.runs t).length → W.pc t i = Q → Q < len → headOf Q = H → H ≤ Q → (∀ m, H ≤ m → m < Q → m ∉ wgLs ∧ m ∉ barLs 2) → Q - H ≤ i ∧ W.pc t (i - (Q - H)) = H ∧ cntL wgLs (W.st t) i = cntL wgLs (W.st t) (i - (Q - H)) ∧ tk W t i = tk W t (i - (Q - H)) := fun {Q H i} q1 q2 q3 q4 q5 q6 => by
    obtain ⟨r1, r2⟩ := T.stretch q1 q2 q3
    rw [q4] at r1 r2
    have r3 : ∀ m, i - (Q - H) ≤ m → m < i → W.pc t m ∉ wgLs ∧ W.pc t m ∉ barLs 2 := fun m s1 s2 => by
      have := r2 (i - m) (by omega)
      rw [show i - (i - m) = m by omega] at this
      rw [show W.pc t m = Q - (i - m) from this]
      exact q6 _ (by omega) (by omega)
    refine ⟨r1, ?_, cntL_flat (by omega) fun m s1 s2 => (r3 m s1 s2).1, cntL_flat (by omega) fun m s1 s2 => (r3 m s1 s2).2⟩
    have := r2 (Q - H) le_rfl
    change (W.st t _).pc = H; rw [this]; omega
  have clr : ∀ {a n : Nat}, ((List.range n).all fun j => !inB wgLs (a + j) && !inB (barLs 2) (a + j)) = true → ∀ m, a ≤ m → m < a + n → m ∉ wgLs ∧ m ∉ barLs 2 := fun {a n} q1 m q2 q3 => by
    have := List.all_eq_true.1 q1 (m - a) (List.mem_range.2 (by omega))
    rw [show a + (m - a) = m by omega] at this
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
    exact ⟨fun h => by rw [inB_iff.2 h] at this; exact absurd this.1 (by decide), fun h => by rw [inB_iff.2 h] at this; exact absurd this.2 (by decide)⟩
  obtain ⟨a1, a2, a3, a4⟩ := flat hi.le hpc h7 h1 h5.le fun m q1 q2 => clr h13 m q1 (by omega)
  generalize hj : i - (P - E) = j at a2 a3 a4
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := by
    cases j with
    | zero => exfalso; have h9 : W.pc t 0 = 0 := T.pc0; omega
    | succ m => exact ⟨m, rfl⟩
  have hm : m < (W.runs t).length := by omega
  have b1 := List.all_eq_true.1 h11 _ (came_from W hm a2 (by omega) h3)
  rw [Bool.or_eq_true] at b1
  rcases b1 with b1 | b1
  · have b1 : W.pc t m = X := Nat.eq_of_beq_eq_true b1
    have hXY := clr h14
    obtain ⟨c1, c2, c3, c4⟩ := flat hm.le b1 h8 h2 h6.le fun m q1 q2 => hXY m q1 (by omega)
    generalize hj' : m - (X - Y) = j' at c2 c3 c4
    obtain ⟨m', rfl⟩ : ∃ m', j' = m' + 1 := by
      cases j' with
      | zero => exfalso; have h9 : W.pc t 0 = 0 := T.pc0; omega
      | succ m => exact ⟨m, rfl⟩
    have hm' : m' < (W.runs t).length := by omega
    obtain ⟨y, y1, y2⟩ := List.any_eq_true.1 (List.all_eq_true.1 h12 _ (came_from W hm' c2 (by omega) h4))
    simp only [Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true'] at y2
    obtain ⟨⟨y2, y3⟩, y4⟩ := y2
    have y5 := List.all_eq_true.1 tests_plain y y1
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at y5
    have hX := hXY X h6.le (by omega)
    refine ⟨m', by omega, ?_, ?_, .inr ⟨y, y1, y2, y3, fun h => ?_⟩⟩
    · rw [a3, cntL_step, ite_eq_right (show (W.st t m).pc ∉ wgLs by rw [show (W.st t m).pc = X from b1]; exact hX.1), Nat.add_zero, c3, cntL_step, ite_eq_right]; · rfl
      intro h; rw [show (W.st t m').pc = y.1 from y2.symm] at h; rw [inB_iff.2 h] at y5; exact absurd y5.1 (by decide)
    · rw [a4]
      change cntL _ _ _ = _
      rw [cntL_step, ite_eq_right (show (W.st t m).pc ∉ barLs 2 by rw [show (W.st t m).pc = X from b1]; exact hX.2), Nat.add_zero]
      change tk W t m = _
      rw [c4]; change cntL _ _ _ = _
      rw [cntL_step, ite_eq_right]; · rfl
      intro h; rw [show (W.st t m').pc = y.1 from y2.symm] at h; rw [inB_iff.2 h] at y5; exact absurd y5.2 (by decide)
    · rw [c2] at h; rw [← h, Nat.beq_refl] at y4; cases y4
  · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at b1
    refine ⟨m, by omega, ?_, ?_, .inl b1.1.1⟩
    · rw [a3, cntL_step, ite_eq_right]; · rfl
      intro h; rw [inB_iff.2 (show W.pc t m ∈ wgLs from h)] at b1; exact absurd b1.1.2 (by decide)
    · rw [a4]; change cntL _ _ _ = _
      rw [cntL_step, ite_eq_right]; · rfl
      intro h; rw [inB_iff.2 (show W.pc t m ∈ barLs 2 from h)] at b1; exact absurd b1.2 (by decide)
end Lachesis.MegaMoe.Epi
