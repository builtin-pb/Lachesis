import Kernels.MegaMoe.Jobs5

/-! # From a ticket to its task

A lane that heard a ticket below the tasks' number goes on to tell that task; so do its mates. -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

section
variable {e : Env Nat Loc} {rs : List Rec} {z : State} {st : Nat → State} {ρ : Nat → Valuation}
/-- **From the lines `F` a thread is in `S`** until it comes to line `K`. -/
theorem Way.inside (T : Way e rs z st ρ) {i j K : Nat} {F : List Nat} {S : List (Nat × Nat)} (ok : onceOk K F S = true) (hij : i < j) (hj : j ≤ rs.length) (hl : (st j).pc < len) (hp : (st i).pc ∈ F) (h : cnt st K i = cnt st K j) : within S (st j).pc = true := by
  unfold onceOk at ok
  rw [Bool.and_eq_true] at ok
  have hF : ∀ p ∈ F, ∀ q ∈ Warp.succs p (line p).1 (line p).2, within S q = true := fun p h => by
    have := List.all_eq_true.1 ok.1 p h
    simp only [Bool.and_eq_true] at this
    exact List.all_eq_true.1 this.2
  have hS : ∀ p, within S p = true → p ≠ K → ∀ q ∈ Warp.succs p (line p).1 (line p).2, within S q = true := fun p h hne => by
    obtain ⟨⟨a, b⟩, h1, h2⟩ := List.any_eq_true.1 h
    simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h2
    have := List.all_eq_true.1 (List.all_eq_true.1 ok.2 _ h1) (p - a) (List.mem_range.2 (by omega))
    rw [show a + (p - a) = p by omega, Bool.or_eq_true, beq_dec, decide_eq_true_eq] at this
    exact List.all_eq_true.1 (this.resolve_left hne)
  have low : ∀ m ≤ j, (st m).pc ≠ len := fun m hm h0 => by
    rcases Nat.lt_or_eq_of_le hm with h1 | rfl
    · exact T.goes_len (i := m) (by omega) h0
    · omega
  have key : ∀ n, i + 1 + n ≤ j → within S (st (i + 1 + n)).pc = true := by
    intro n
    induction n with
    | zero =>
      intro hn
      exact hF _ hp _ ((T.goes (i := i) (by omega)).resolve_left (low _ (by omega))).1
    | succ n ih =>
      intro hn
      refine hS _ (ih (by omega)) (fun hK => ?_) _ ((T.goes (i := i + 1 + n) (by omega)).resolve_left (low _ (by omega))).1
      have h1 := T.cnt_mono (K := K) (show i ≤ i + 1 + n by omega)
      have h2 := T.cnt_mono (K := K) (show i + 1 + n + 1 ≤ j by omega)
      simp only [cnt] at h2; rw [ite_eq_left hK] at h2; omega
  have := key (j - (i + 1)) (by omega)
  rwa [show i + 1 + (j - (i + 1)) = j by omega] at this

/-- The first visit to a line since. -/
theorem first_after {st : Nat → State} {K i : Nat} : ∀ {j}, cnt st K i < cnt st K j → i ≤ j → ∃ r, i ≤ r ∧ r < j ∧ (st r).pc = K ∧ cnt st K r = cnt st K i
  | 0, h, h1 => by rw [show i = 0 by omega] at h; omega
  | j + 1, h, h1 => by
    by_cases h2 : cnt st K i < cnt st K j
    · by_cases h3 : i ≤ j
      · obtain ⟨r, a, b, c⟩ := first_after h2 h3; exact ⟨r, a, by omega, c⟩
      · rw [show i = j + 1 by omega] at h; omega
    · have h3 : i ≤ j := by
        by_contra h3; rw [show i = j + 1 by omega] at h; omega
      simp only [cnt] at h
      by_cases h4 : (st j).pc = K
      · refine ⟨j, h3, by omega, h4, ?_⟩
        rw [ite_eq_left h4] at h
        have : ∀ {a b}, a ≤ b → cnt st K a ≤ cnt st K b := fun {a b} hab => by
          induction b with
          | zero => rw [show a = 0 by omega]
          | succ b ih => 
            rcases Nat.lt_or_eq_of_le hab with h5 | h5
            · exact (ih (by omega)).trans (by simp only [cnt]; omega)
            · rw [h5]
        have := this h3; omega
      · rw [ite_eq_right h4] at h; omega
end

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

def flatOn (p n : Nat) : Bool := (List.range n).all fun q => plain (line (p + q)).2 && !(line (p + q)).2.holds
theorem flats : (flatOn 1289 9 = true ∧ flatOn 1310 7 = true ∧ flatOn 2592 9 = true ∧ flatOn 2613 7 = true ∧ flatOn 1317 1 = true ∧ flatOn 1287 2 = true ∧ flatOn 1309 1 = true ∧ flatOn 2590 2 = true ∧ flatOn 2612 1 = true) ∧
    line 1298 = (some (978, true), .bra 1317) ∧ look (bankAt 1298) 978 = some (.binary (.or 1) (.binary (.setp .lt 32 false) (.var 10412) (limE 3)) (.binary (.setp .lt 32 false) (.binary (.shl 32) (.var 9804) (.lit 4)) (.lit 148))) := by decide +kernel
theorem once_ends : onceOk 1270 [1317] [(1264, 1271), (1318, 1367), (2580, 2731), (5923, 5924)] = true ∧ onceOk 1270 [2620] [(1264, 1271), (2621, 2731), (5923, 5924)] = true ∧ onceOk 1270 [1319] [(1264, 1271), (1320, 1367), (2678, 2731), (5923, 5924)] = true ∧ onceOk 1270 [2678] [(1264, 1271), (2679, 2731), (5923, 5924)] = true := by decide +kernel
theorem yes_or {a b : Prop} [Decidable a] [Decidable b] (h : a) : ((if a then 1 else 0) ||| (if b then 1 else 0)) % 2 ^ 1 ≠ 0 := by
  by_cases hb : b <;> simp_all

namespace World
variable {N : Nat → Nat}

/-- Straight on. -/
theorem ahead {t : Thread k} {p J : Nat} (hJ : J ≤ (W.runs t).length) : ∀ {n g}, flatOn p n = true → W.pc t g = p → g ≤ J → (∀ q < n, W.pc t J ≠ p + q) → g + n ≤ J ∧ W.pc t (g + n) = p + n := by
  intro n
  induction n with
  | zero => intro g _ h1 h2 _; exact ⟨h2, h1⟩
  | succ n ih =>
    intro g hf h1 h2 h3
    have hf' : flatOn p n = true := List.all_eq_true.2 fun q hq => List.all_eq_true.1 hf q (List.mem_range.2 (by have := List.mem_range.1 hq; omega))
    obtain ⟨h4, h5⟩ := ih hf' h1 h2 fun q hq => h3 q (by omega)
    have h6 : g + n < J := by
      rcases Nat.lt_or_eq_of_le h4 with h | h
      · exact h
      · exact absurd (h ▸ h5) (h3 n (by omega))
    have h7 := List.all_eq_true.1 hf n (List.mem_range.2 (by omega))
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h7
    have h8 := ((W.way t).nx (show g + n < (W.runs t).length by omega)).straight (g := (line (W.st t (g + n)).pc).1) (i := (line (W.st t (g + n)).pc).2) rfl (by rw [show (W.st t (g + n)).pc = p + n from h5]; exact h7.1) (.inl (by rw [show (W.st t (g + n)).pc = p + n from h5]; exact h7.2))
    exact ⟨h6, by change (W.st t (g + n + 1)).pc = _; rw [h8]; change W.pc t (g + n) + 1 = _; omega⟩

/-- **A lane that heard a low ticket comes to its task.** -/
theorem win_out (TN : Lanes W N) {t : Thread k} {g s T J : Nat} (hs : s ∈ shufL) (hG : W.Got t g s T J) (hT : T < wd s * sumTo N 32) (hJ : J ≤ (W.runs t).length) (hp : W.Past t J) (hpc : W.pc t J = 2678) :
    W.Won N t J s g T ∧ ∃ j, J = j + 1 ∧ (1310 < s → W.pc t j = 2677 ∧ W.ρ t j 137890 = T / wd s) := by
  obtain ⟨⟨f1, f2, f3, f4, f5, -, -, -, -⟩, f10, f11⟩ := flats
  obtain ⟨o1, o2, o3, o4⟩ := once_ends
  obtain ⟨j, rfl⟩ : ∃ j, J = j + 1 := ⟨J - 1, by have := hG.1; omega⟩
  have T' := W.way t
  have hj : j < (W.runs t).length := hJ
  have hB := sum_blk TN.small
  obtain ⟨g1, g2, g3, g4⟩ := hG
  -- the claim's end
  have low : ∀ s1 s2, s1 ∈ shufL → s2 ∈ shufL → ∀ s g, s = s1 ∨ s = s2 → g < (W.runs t).length → W.Past t (g + 1) → W.pc t g = s → W.ρ t (g + 1) (ans s 0) < 2 ^ 32 := fun s1 s2 m1 m2 s g hs hg hpg hpc =>
    ticket_low (by rcases hs with rfl | rfl <;> assumption) hg hpg hpc
  have cs : ∀ m, g ≤ m → m ≤ j + 1 → cnt (W.st t) 1270 m = cnt (W.st t) 1270 (j + 1) := fun m h1 h2 => by
    have h3 := T'.cnt_mono (K := 1270) h1
    have h4 := T'.cnt_mono (K := 1270) h2
    omega
  have uniq : ∀ {s' g' T0}, W.Got t g' s' T0 (g + gap s + 1) → s' = s → g + gap s < j + 1 → T0 = T := fun {s' g' T0} h h0 h1 => by
    obtain ⟨a1, a2, a3, a4⟩ := h
    subst h0
    have h2 : cnt (W.st t) 1270 g' = cnt (W.st t) 1270 g := by rw [a3, cs _ (by omega) (by omega), g3]
    have : g' = g := by
      have h3 : ∃ K p v b, (K, p, s', v, b) ∈ draws := by
        simp only [shufL, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl | rfl
        exacts [⟨_, _, _, _, .head _⟩, ⟨_, _, _, _, .tail _ (.head _)⟩, ⟨_, _, _, _, .tail _ (.tail _ (.head _))⟩, ⟨_, _, _, _, .tail _ (.tail _ (.tail _ (.head _)))⟩]
      obtain ⟨_, _, _, _, h3⟩ := h3
      rcases (draw_text h3).on with on | on <;> exact T'.once_eq on (by omega) (by omega) (by rw [show (W.st t g').pc = s' from a2]; simp) (by rw [show (W.st t g).pc = s' from g2]; simp) h2
    subst this
    rw [← a4, g4]
  have settle : g + gap s + 1 < j + 1 ∧ W.pc t (g + gap s) = s + gap s ∧ W.pc t (g + gap s + 1) = endOf s ∧ (s ≤ 1310 → W.ρ t (g + gap s + 1) 120482 = 0) ∧ (1310 < s → W.ρ t (g + gap s + 1) 137888 = 0) := by
    simp only [shufL, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · obtain ⟨h1, h2⟩ := ahead hJ f1 g2 g1.le fun q hq => by rw [hpc]; omega
      have h1' : g + 9 < j + 1 := by
        rcases Nat.lt_or_eq_of_le h1 with h | h
        · exact h
        · rw [h, hpc] at h2; cases h2
      have h3 : W.pc t (g + 9 + 1) = 1317 := by
        by_contra hne
        have h4 := (took_br (show g + 9 < (W.runs t).length by omega) h2 f10 f11).2 hne
        have h5 := sum_is TN (show g + 9 ≤ (W.runs t).length by omega) (hp.mono (by omega)) (by rw [h2]; decide) (by rw [h2]; decide)
        have h6 := T'.still' (q := 1290) (show g + 9 ≤ (W.runs t).length by omega) h2 (by decide) (by decide +kernel) (by decide) (t := .var 10412) (by decide)
        change W.ρ t (g + 9) 10412 = W.ρ t (g + 9 - (1298 - 1290)) (ans 1289 0) at h6
        rw [show g + 9 - (1298 - 1290) = g + 1 by omega, g4] at h6
        simp only [limE, Term.eval, op_or, op_lt] at h4
        have hT32 := ticket_low (by simp [shufL]) (g1.trans_le hJ) (hp.mono (by omega)) g2
        rw [g4] at hT32
        rw [h5, op_shl _ _ _ (by decide) (by decide), (claim_nums (e := 3) (a := 0) hB (by decide) (by decide)).1, h6, Nat.mod_eq_of_lt hT32] at h4
        exact yes_or hT h4
      have h4 : g + 9 + 1 ≠ j + 1 := fun h => by rw [h, hpc] at h3; cases h3
      obtain ⟨s', g', T0, h5, h6, h7⟩ := claimed_by TN claim1 (show g + 9 < (W.runs t).length by omega) (hp.mono (by omega)) h3 (low _ _ (by simp [shufL]) (by simp [shufL]))
      rcases h5 with ⟨rfl, -, -⟩ | ⟨-, h5, -⟩
      · refine ⟨by change g + 9 + 1 < _; omega, h2, h3, fun _ => ?_, by omega⟩
        obtain rfl := uniq h6 rfl h1'
        exact (h7.resolve_right fun h => absurd hT (Nat.not_lt.2 h.1)).2.1
      · rw [h2] at h5; cases h5
    · obtain ⟨h1, h2⟩ := ahead hJ f2 g2 g1.le fun q hq => by rw [hpc]; omega
      have h1' : g + 7 < j + 1 := by
        rcases Nat.lt_or_eq_of_le h1 with h | h
        · exact h
        · rw [h, hpc] at h2; cases h2
      obtain ⟨-, h3⟩ := ahead (n := 6) hJ (by exact List.all_eq_true.2 fun q hq => List.all_eq_true.1 f2 q (List.mem_range.2 (by have := List.mem_range.1 hq; omega))) g2 g1.le fun q hq => by rw [hpc]; omega
      obtain ⟨s', g', T0, h5, h6, h7⟩ := claimed_by TN claim1 (show g + 6 < (W.runs t).length by omega) (hp.mono (by omega)) h2 (low _ _ (by simp [shufL]) (by simp [shufL]))
      rcases h5 with ⟨-, h5, -⟩ | ⟨rfl, -, -⟩
      · rw [h3] at h5; cases h5
      · refine ⟨h1', h3, h2, fun _ => ?_, by omega⟩
        obtain rfl := uniq h6 rfl (show g + 6 < j + 1 by omega)
        exact (h7.resolve_right fun h => absurd hT (Nat.not_lt.2 h.1)).2.1
    · obtain ⟨h1, h2⟩ := ahead hJ f3 g2 g1.le fun q hq => by rw [hpc]; omega
      have h1' : g + 9 < j + 1 := by
        rcases Nat.lt_or_eq_of_le h1 with h | h
        · exact h
        · rw [h, hpc] at h2; cases h2
      have h3 : W.pc t (g + 9 + 1) = 2620 := by
        by_contra hne
        have h4 := (took_br (show g + 9 < (W.runs t).length by omega) h2 line2601.1 line2601.2.1).2 hne
        have h5 := sum_is TN (show g + 9 ≤ (W.runs t).length by omega) (hp.mono (by omega)) (by rw [h2]; decide) (by rw [h2]; decide)
        have h6 := T'.still' (q := 2593) (show g + 9 ≤ (W.runs t).length by omega) h2 (by decide) (by decide +kernel) (by decide) (t := .var 20836) (by decide)
        change W.ρ t (g + 9) 20836 = W.ρ t (g + 9 - (2601 - 2593)) (ans 2592 0) at h6
        rw [show g + 9 - (2601 - 2593) = g + 1 by omega, g4] at h6
        simp only [limE, Term.eval, op_or, op_lt] at h4
        have hT32 := ticket_low (by simp [shufL]) (g1.trans_le hJ) (hp.mono (by omega)) g2
        rw [g4] at hT32
        rw [h5, op_shl _ _ _ (by decide) (by decide), (claim_nums (e := 2) (a := 0) hB (by decide) (by decide)).1, h6, Nat.mod_eq_of_lt hT32] at h4
        exact yes_or hT h4
      have h4 : g + 9 + 1 ≠ j + 1 := fun h => by rw [h, hpc] at h3; cases h3
      obtain ⟨s', g', T0, h5, h6, h7⟩ := claimed_by TN claim2 (show g + 9 < (W.runs t).length by omega) (hp.mono (by omega)) h3 (low _ _ (by simp [shufL]) (by simp [shufL]))
      rcases h5 with ⟨rfl, -, -⟩ | ⟨-, h5, -⟩
      · refine ⟨by change g + 9 + 1 < _; omega, h2, h3, by omega, fun _ => ?_⟩
        obtain rfl := uniq h6 rfl h1'
        exact (h7.resolve_right fun h => absurd hT (Nat.not_lt.2 h.1)).2.1
      · rw [h2] at h5; cases h5
    · obtain ⟨h1, h2⟩ := ahead hJ f4 g2 g1.le fun q hq => by rw [hpc]; omega
      have h1' : g + 7 < j + 1 := by
        rcases Nat.lt_or_eq_of_le h1 with h | h
        · exact h
        · rw [h, hpc] at h2; cases h2
      obtain ⟨-, h3⟩ := ahead (n := 6) hJ (by exact List.all_eq_true.2 fun q hq => List.all_eq_true.1 f4 q (List.mem_range.2 (by have := List.mem_range.1 hq; omega))) g2 g1.le fun q hq => by rw [hpc]; omega
      obtain ⟨s', g', T0, h5, h6, h7⟩ := claimed_by TN claim2 (show g + 6 < (W.runs t).length by omega) (hp.mono (by omega)) h2 (low _ _ (by simp [shufL]) (by simp [shufL]))
      rcases h5 with ⟨-, h5, -⟩ | ⟨rfl, -, -⟩
      · rw [h3] at h5; cases h5
      · refine ⟨h1', h3, h2, by omega, fun _ => ?_⟩
        obtain rfl := uniq h6 rfl (show g + 6 < j + 1 by omega)
        exact (h7.resolve_right fun h => absurd hT (Nat.not_lt.2 h.1)).2.1
  obtain ⟨a1, a2, a3, a4, a5⟩ := settle
  have aA := cs (g + gap s + 1) (by omega) a1.le
  -- a first claim that held goes on to its telling
  have first : s ≤ 1310 → W.pc t j ≠ 1317 ∧ W.pc t j ≠ 1318 ∧ W.pc t j ≠ 1319 → within [(1264, 1271), (1320, 1367), (2678, 2731), (5923, 5924)] (W.pc t j) = true := fun h1 h2 => by
    rw [endOf, ite_eq_left h1] at a3
    obtain ⟨b1, b2⟩ := ahead (J := j) hj.le f5 a3 (by omega) fun q hq => by rw [show q = 0 by omega]; exact h2.1
    have b3 : g + gap s + 1 + 1 < j := by
      rcases Nat.lt_or_eq_of_le b1 with h | h
      · exact h
      · rw [h] at b2; exact absurd b2 h2.2.1
    obtain ⟨-, -, -, -, -, -, q1, q2⟩ := edges1360
    have b4 : W.pc t (g + gap s + 1 + 1 + 1) = 1319 := by
      have h3 := ((W.way t).goes (i := g + gap s + 1 + 1) (by omega)).resolve_left fun h => T'.goes_len (by omega) h
      rw [show (W.st t (g + gap s + 1 + 1)).pc = 1318 from b2, q1] at h3
      by_contra hne
      have h4 := (took_br (show g + gap s + 1 + 1 < (W.runs t).length by omega) b2 q1 q2).1 hne
      have h5 : W.ρ t (g + gap s + 1 + 1) 120482 = W.ρ t (g + gap s + 1) 120482 := by
        by_contra hc
        have := head_change W (q := 1317) (show g + gap s + 1 < (W.runs t).length by omega) (by decide) (by decide +kernel) hc
        rw [b2] at this; cases this
      exact h4 (by change W.ρ t _ 120482 = 0; rw [h5, a4 h1])
    refine T'.inside o3 (i := g + gap s + 1 + 1 + 1) (j := j) ?_ hj.le (T'.pc_lt hj) (by rw [show (W.st t (g + gap s + 1 + 1 + 1)).pc = 1319 from b4]; simp) (by rw [cs _ (by omega) (by omega), cs j (by omega) (by omega)])
    rcases Nat.lt_or_eq_of_le (show g + gap s + 1 + 1 + 1 ≤ j by omega) with h | h
    · exact h
    · rw [h] at b4; exact absurd b4 h2.2.2
  have second : 1310 < s → W.pc t j ≠ 2620 → within [(1264, 1271), (2621, 2731), (5923, 5924)] (W.pc t j) = true := fun h1 h2 => by
    rw [endOf, ite_eq_right (by omega)] at a3
    refine T'.inside o2 (i := g + gap s + 1) (j := j) ?_ hj.le (T'.pc_lt hj) (by rw [show (W.st t (g + gap s + 1)).pc = 2620 from a3]; simp) (by rw [aA, cs j (by omega) (by omega)])
    rcases Nat.lt_or_eq_of_le (show g + gap s + 1 ≤ j by omega) with h | h
    · exact h
    · rw [h] at a3; exact absurd a3 h2
  rcases out TN hj hp hpc with ⟨s', g', T0, hW, h1, h2, h3, h4, h5⟩ | ⟨-, h1, A, h2, h3, h4, h5⟩
  · have hsame : endOf s = endOf s' := by
      by_cases c1 : s ≤ 1310 <;> by_cases c2 : s' ≤ 1310
      · simp [endOf, c1, c2]
      · rcases h1 with ⟨h, -⟩ | ⟨-, h, -⟩
        · omega
        · have := first c1 (by rw [h]; decide); rw [h] at this; cases this
      · rcases h1 with ⟨-, h⟩ | ⟨h, -, -⟩
        · have := second (by omega) (by rw [h]; decide); rw [h] at this; cases this
        · omega
      · simp [endOf, c1, c2]
    have hA : g + gap s + 1 = g' + gap s' + 1 := by
      have h6 : cnt (W.st t) 1270 (g + gap s + 1) = cnt (W.st t) 1270 (g' + gap s' + 1) := by rw [aA, h5]
      rw [← hsame] at h4
      by_cases c1 : s ≤ 1310
      · rw [endOf, ite_eq_left c1] at a3 h4
        exact T'.once_eq o1 (by omega) (by omega) (by rw [show (W.st t (g + gap s + 1)).pc = _ from a3]; simp) (by rw [show (W.st t (g' + gap s' + 1)).pc = _ from h4]; simp) h6
      · rw [endOf, ite_eq_right c1] at a3 h4
        exact T'.once_eq o2 (by omega) (by omega) (by rw [show (W.st t (g + gap s + 1)).pc = _ from a3]; simp) (by rw [show (W.st t (g' + gap s' + 1)).pc = _ from h4]; simp) h6
    have hs2 : s = s' := by
      rw [show g + gap s = g' + gap s' by omega, h3] at a2
      have h6 := hW.1
      simp only [shufL, List.mem_cons, List.not_mem_nil, or_false] at hs h6
      rcases hs with rfl | rfl | rfl | rfl <;> rcases h6 with rfl | rfl | rfl | rfl <;> first | rfl | exact absurd a2 (by decide)
    subst hs2
    obtain rfl : g = g' := by omega
    obtain rfl : T0 = T := by rw [← hW.2.1.2.2.2, g4]
    exact ⟨hW, j, rfl, fun h => (h1.resolve_left (by omega)).2⟩
  · exfalso
    by_cases c1 : s ≤ 1310
    · have := first c1 (by rw [h1]; decide); rw [h1] at this; cases this
    · rw [endOf, ite_eq_right c1] at a3
      have h6 := T'.once_eq o2 (i := g + gap s + 1) (j := A) (by omega) (by omega) (by rw [show (W.st t (g + gap s + 1)).pc = _ from a3]; simp) (by rw [show (W.st t A).pc = _ from h3]; simp) (by rw [aA, h4])
      rw [← h6, a5 (by omega)] at h5; cases h5
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.win_out
