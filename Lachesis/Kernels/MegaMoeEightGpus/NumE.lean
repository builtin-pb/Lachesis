import Kernels.MegaMoeEightGpus.DataSent
import Kernels.MegaMoeEightGpus.DataToken
import Kernels.MegaMoeEightGpus.LackB1
import Kernels.MegaMoeEightGpus.Jobs
import Kernels.MegaMoeEightGpus.EpiE

/-! # In a run that ends every task is done: which lanes come through which of its rounds -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t u v : Thread k} {i j : Nat} {own : Bool} {p q x c : Nat}

/-- From `A` one stays in `R` till one comes to `K`, but for the ways `X`; and `Z` is not in `R`. -/
def ontoOk (A K Z : Nat) (R X : List (Nat × Nat)) : Bool := within R A && !within R Z && R.all fun (a, b) => Nat.ble b len && (List.range (b - a)).all fun j =>
  (Warp.succs (a + j) (line (a + j)).1 (line (a + j)).2).all fun q => within R q || Nat.beq q K || X.any fun e => Nat.beq e.1 (a + j) && Nat.beq e.2 q

theorem onto {A K Z : Nat} {R X : List (Nat × Nat)} (ok : ontoOk A K Z R X = true) (hA : W.pc t i = A) (hj : j < (W.runs t).length) (hZ : W.pc t j = Z) (hij : i ≤ j) (hX : ∀ m, i ≤ m → m < j → ∀ e ∈ X, W.pc t m = e.1 → W.pc t (m + 1) ≠ e.2) :
    ∃ m, i < m ∧ m ≤ j ∧ W.pc t m = K ∧ ∀ x, i ≤ x → x < m → within R (W.pc t x) = true := by
  unfold ontoOk at ok
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at ok
  obtain ⟨⟨h1, h2⟩, h3⟩ := ok
  have T := W.way t
  have key : ∀ n, (∃ m, i < m ∧ m ≤ j ∧ W.pc t m = K ∧ ∀ x, i ≤ x → x < m → within R (W.pc t x) = true) ∨ (i + n ≤ j → ∀ x, i ≤ x → x ≤ i + n → within R (W.pc t x) = true) := by
    intro n
    induction n with
    | zero => right; intro _ x a b; rw [show x = i by omega, hA]; exact h1
    | succ n ih =>
      rcases ih with h | h
      · exact .inl h
      by_cases hn : i + (n + 1) ≤ j
      swap
      · exact .inr fun h => absurd h hn
      have hall := h (by omega)
      have hr := hall (i + n) (by omega) le_rfl
      have hil : i + n < (W.runs t).length := by omega
      obtain ⟨⟨a, b⟩, e1, e2⟩ := List.any_eq_true.1 hr
      simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at e2
      have h4 := List.all_eq_true.1 h3 _ e1
      dsimp only at h4
      rw [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at h4
      have h5 := List.all_eq_true.1 h4.2 (W.pc t (i + n) - a) (List.mem_range.2 (by omega))
      rw [show a + (W.pc t (i + n) - a) = W.pc t (i + n) by omega] at h5
      have hs : W.pc t (i + n + 1) ∈ Warp.succs (W.pc t (i + n)) (line (W.pc t (i + n))).1 (line (W.pc t (i + n))).2 := by
        rcases T.goes hil with h6 | ⟨h6, -⟩
        · exact (T.goes_len (i := i + n + 1) (by omega) h6).elim
        · exact h6
      have h7 := List.all_eq_true.1 h5 _ hs
      simp only [Bool.or_eq_true, Nat.beq_eq, List.any_eq_true, Bool.and_eq_true] at h7
      rcases h7 with (h7 | h7) | ⟨e, h7, h8, h9⟩
      · right; intro _ x a b
        rcases Nat.lt_or_eq_of_le b with b | rfl
        · exact hall x a (by omega)
        · exact h7
      · left; exact ⟨i + n + 1, by omega, by omega, h7, fun x a b => hall x a (by omega)⟩
      · exact absurd h9.symm (hX (i + n) (by omega) (by omega) e h7 h8.symm)
  rcases key (j - i) with h | h
  · exact h
  · have := h (by omega) j hij (by omega)
    rw [hZ, h2] at this; cases this

/-! ## The tasks -/

theorem kind_pos (own second : Bool) : kindOf own second ≠ 0 := by unfold kindOf; cases own <;> cases second <;> decide

namespace World
/-- Somebody is past the farewell, in a run that ended. -/
theorem some_aft (F : Finished W) : ∃ (e : W.E) (t : Thread k) (i j : Nat) (y : Ev Loc), W.H.ev e = .own t (t, i) j y ∧ W.Aft t i := by
  obtain ⟨v, -, v2, -⟩ := W.thread 0 0 0 (by decide) (by decide) (by decide)
  obtain ⟨z, n, m, hz⟩ := F.ended (k.th v)
  exact ⟨z, v, n, m, _, hz, exit_aft hz (by omega)⟩

/-- **Every thread that takes tasks goes through each of its pair's, to the end**: it is at its wait for the task at `r1`, at the next wait at `r2`, and in the task's round between them. -/
theorem gone_through (F : Finished W) {c n kd b s : Nat} (h : W.Tasked c n kd b s) (hk : kd ≠ 0) (hv : World.Con v) (hl : ld v.1 = ld c) :
    ∃ r1 r2, r1 < r2 ∧ r2 < (W.runs v).length ∧ W.Past v r2 ∧ W.pc v r1 = (lp v).K ∧ W.pc v r2 = (lp v).K ∧ ∀ m, r1 < m → m ≤ r2 → W.rnd v m = n + 1 := by
  obtain ⟨e, t, i, j, y, he, hA⟩ := some_aft F
  obtain ⟨c', n', h', H⟩ := World.jobs_over F.uses F.totals.toSums F.opened he hA (job_is F.totals.toSums h hk)
  obtain ⟨g1, rfl⟩ := World.job_once F.uses F.totals.toSums F.opened h h' hk
  obtain ⟨e2, i2, j2, y2, f1, f2, f3⟩ := H v hv (hl.trans g1)
  have hi := ev_lt f1
  have hp := past_of f1
  obtain ⟨r2, q1, q2, q3⟩ := visit_nth (st := W.st v) (K := (lp v).K) (n := n + 1) (i := i2) (by unfold rnd at f3; omega)
  obtain ⟨r1, p1, p2, p3⟩ := visit_nth (st := W.st v) (K := (lp v).K) (n := n) (i := r2) (by omega)
  refine ⟨r1, r2, p1, q1.trans hi, hp.mono q1.le, p2, q2, fun m m1 m2 => ?_⟩
  have h1 := (W.way v).cnt_mono (K := (lp v).K) (show r1 + 1 ≤ m from m1)
  have h2 := (W.way v).cnt_mono (K := (lp v).K) m2
  simp only [cnt, ite_eq_left p2] at h1
  unfold rnd; omega
end World

/-- **Every task is made**: 24 for the first matrix and 28 for the second, of the tile of every row that is there. -/
theorem tasks_made (F : Finished W) (A : Sits W own p q x c) : (∀ s < 24, ∃ c n, W.Tasked c n (kindOf own false) (p / 192) s) ∧ ∀ s < 28, ∃ c n, W.Tasked c n (kindOf own true) (p / 192) s := by
  obtain ⟨e, t, i, j, y, he, hA⟩ := World.some_aft F
  have key : ∀ {kd s}, Is k C kd (p / 192) s → ∃ c n, W.Tasked c n kd (p / 192) s := fun h => by
    obtain ⟨c, n, h, -⟩ := World.jobs_over F.uses F.totals.toSums F.opened he hA h; exact ⟨c, n, h⟩
  cases own with
  | true =>
    obtain ⟨rfl, rfl, rfl, hx⟩ : q = k.r ∧ p = x ∧ c = 6 ∧ x < k.rows := A
    have hb : p / 192 < Arith.blk k.rows := by unfold Arith.blk; omega
    exact ⟨fun s hs => key (.inr (.inr (.inl ⟨rfl, hb, hs⟩))), fun s hs => key (.inr (.inr (.inr ⟨rfl, hb, hs⟩)))⟩
  | false =>
    obtain ⟨h1, m, h2, h3⟩ := sits_expert F A
    have hb : p / 192 < blocksTo k C 48 := by
      have h4 : Arith.off (rowsFor k C) (C.expert k.j q x c % 48 + 1) = _ := Arith.off_succ _
      have h5 : Arith.off (rowsFor k C) (C.expert k.j q x c % 48 + 1) ≤ Arith.off (rowsFor k C) 48 := Arith.off_mono (by omega)
      unfold blocksTo at h3 ⊢; omega
    exact ⟨fun s hs => key (.inl ⟨rfl, hb, hs⟩), fun s hs => key (.inr (.inl ⟨rfl, hb, hs⟩))⟩

/-- And the row is one of those that the task counts. -/
theorem row_fits (F : Finished W) (A : Sits W own p q x c) {second : Bool} {c' n s : Nat} (J : W.Tasked c' n (kindOf own second) (p / 192) s) : ∃ h, W.Posted c' n 5 h ∧ p % 192 < h := by
  have S := F.totals.toSums
  obtain ⟨h, h5⟩ := World.word_each J.1 (x' := 5) (by decide)
  obtain ⟨e, h1⟩ := World.word_each J.1 (x' := 1) (by decide)
  obtain ⟨m, h2⟩ := World.word_each J.1 (x' := 2) (by decide)
  refine ⟨h, h5, ?_⟩
  cases own with
  | true =>
    obtain ⟨rfl, rfl, rfl, hx⟩ : q = k.r ∧ p = x ∧ c = 6 ∧ x < k.rows := A
    obtain ⟨-, -, -, rfl⟩ := post_shared S J.1 (by cases second <;> simp [kindOf]) h1 h2 J.2.1 h5
    omega
  | false =>
    obtain ⟨u, i, a1, a2, a3, a4, -⟩ : ∃ (u : Thread k) (i : Nat), i < (W.runs u).length ∧ W.Past u i ∧ W.pc u i = 776 ∧ W.place u i = p ∧ rankT.eval (W.ρ u i) = q ∧ W.ρ u i (ans 623 0) = 6 * x + c + 1 ∧ c < 6 := A
    obtain ⟨e', he', y, hy, h3⟩ := place_row S a1 a2 (by unfold Turning; omega)
    rw [a4] at h3
    obtain ⟨g1, g2⟩ := Arith.spot_is (N := rowsFor k C) hy
    obtain ⟨g3, g4⟩ := Arith.row_in hy
    obtain ⟨-, f1, f2, rfl⟩ := post_words S J.1 (by cases second <;> simp [kindOf]) h1 h2 J.2.1 h5
    obtain ⟨rfl, rfl⟩ := Arith.block_one g3 f1 (by rw [← h3] at g1; unfold blocksTo at f2; omega)
    rw [h3, g2]; exact g4
theorem slice_few (F : Finished W) {c' n b s : Nat} {second : Bool} (J : W.Tasked c' n (kindOf own second) b s) : s < (if second then 28 else 24) ∧ 192 * b + 192 ≤ linesOf own := by
  obtain ⟨h, h5⟩ := World.word_each J.1 (x' := 5) (by decide)
  refine ⟨?_, (World.tile_in F.totals.toSums J h5).2⟩
  have hs := tasked_low J
  unfold Kinds at hs
  cases own <;> cases second <;> simp only [kindOf, Bool.false_eq_true, ite_true, ite_false] at hs ⊢ <;> omega

/-! ## A lane's way through a round of the epilogue -/

theorem kind_doms : domOk 3438 [(3439, 5767), (6492, 6502)] = true := by decide +kernel
/-- Where the way parts by the task's kind. -/
def kindTo (kd p : Nat) : Nat := if p = 3477 ∧ kd % 2 = 0 then 5189 else p + 1
theorem kind_parts : ([3441, 3477].all fun p => match line p with
    | (some (r, true), .bra q) => (look (bankAt p) r).any fun c => usesOnly [27604] c && [1, 2, 3, 4].all fun kd => if kindTo kd p = q then !Nat.beq (c.eval fun _ => kd) 0 && !Nat.beq q (p + 1) else Nat.beq (c.eval fun _ => kd) 0
    | _ => false) = true := by decide +kernel
/-- The kind of the round's task. -/
theorem kind_here (hw : 8 ≤ wp t) (hi : i < (W.runs t).length) (hp : W.Past t i) (h : 3439 ≤ W.pc t i ∧ W.pc t i < 5767) : ∃ n, W.rnd t i = n + 1 ∧ W.Posted t.1 n 0 (W.ρ t i 27604) := by
  obtain ⟨n, h1, h2⟩ := World.word_seen (W := W) (p := 3438) (x := 0) (m := 1) (a := 144544) (j := 0) (D := [(3439, 5767), (6492, 6502)]) (by decide) kind_doms (fun q h => by rw [in_lines] at h; unfold tlen; omega) (by decide) (by decide) (by decide) (by decide)
    (by rw [World.epi_lp hw]; decide) hi.le hp (in_lines.2 (.inl h)) (by decide)
  exact ⟨n, h1, h2⟩
theorem kind_next (hw : 8 ≤ wp t) (hi : i < (W.runs t).length) (hp : W.Past t i) {p kd : Nat} (hpc : W.pc t i = p) (hx : p = 3441 ∨ p = 3477) (hk : W.ρ t i 27604 = kd) (h4 : 1 ≤ kd ∧ kd ≤ 4) : W.pc t (i + 1) = kindTo kd p := by
  have h := List.all_eq_true.1 kind_parts p (by simpa using hx)
  split at h
  swap
  · cases h
  rename_i r q hl
  obtain ⟨c, h1, h2⟩ := (Option.any_eq_true _ _).1 h
  rw [Bool.and_eq_true] at h2
  have h3 := List.all_eq_true.1 h2.2 kd (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  have he : c.eval (W.ρ t i) = c.eval fun _ => kd := uses_eval (fun u hu => by rw [List.mem_singleton.1 hu]; exact hk) h2.1
  have hb := took_br hi hpc hl h1
  rw [he] at hb
  have hnext : W.pc t (i + 1) = q ∨ W.pc t (i + 1) = p + 1 := by
    obtain ⟨v, b1, b2, -⟩ := ((W.way t).nx hi).branch (show line (W.st t i).pc = _ from (congrArg line hpc).trans hl)
    have b2 : W.pc t (i + 1) = if v ≠ 0 then q else p + 1 := by rw [← hpc]; exact b2
    split at b2
    · exact .inl b2
    · exact .inr b2
  split at h3
  · rename_i hq
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h3
    by_contra hc
    have := hb.2 (fun h => hc (h.trans hq.symm))
    rw [this] at h3; exact absurd h3.1 (by decide)
  · rename_i hq
    rw [Nat.beq_eq] at h3
    have h5 : W.pc t (i + 1) = p + 1 := by by_contra hc; exact hb.1 hc h3
    rw [h5]
    unfold kindTo at hq ⊢
    split
    · rename_i h6
      exfalso
      obtain ⟨rfl, h6⟩ := h6
      rw [ite_eq_left ⟨rfl, h6⟩] at hq
      have : q = 5189 := by have := hl; rw [show line 3477 = (some (2775, true), .bra 5189) by decide +kernel] at this; cases this; rfl
      exact hq this.symm
    · rfl

/-- A round's rows: 32 of the half's 96, in either epilogue. -/
def testAt (second : Bool) (r : Nat) : Nat := if second then [5214, 5396, 5578].getD r 0 else [3504, 4057, 4605].getD r 0
def roundEnd (second : Bool) : Nat := if second then 5763 else 5156
theorem rounds_ok : ontoOk 3437 3504 3436 [(3437, 3504)] [(3441, 5767), (3477, 5189)] = true ∧ ontoOk 3437 5189 3436 [(3437, 3478)] [(3441, 5767), (3477, 3478)] = true ∧ ontoOk 5189 5214 3436 [(5189, 5214)] [] = true ∧
    ontoOk 3505 4057 3436 [(3505, 4057)] [] = true ∧ ontoOk 4058 4605 3436 [(4058, 4605)] [] = true ∧ ontoOk 4606 5156 3436 [(4606, 5156)] [] = true ∧ ontoOk 5215 5396 3436 [(5215, 5396)] [] = true ∧ ontoOk 5397 5578 3436 [(5397, 5578)] [] = true ∧ ontoOk 5579 5763 3436 [(5579, 5763)] [] = true := by decide +kernel

/-- **A lane of the half comes to each round that has rows**, and on to the end of the rounds. -/
theorem enters_round (F : Finished W) {second : Bool} {c n b s r rr : Nat} (hj : W.Tasked c n (kindOf own second) b s) (hw : 8 ≤ wp v) (hv : ld v.1 = ld c) (h5 : W.Posted c n 5 r) (hrr : rr < 3) (hr : 96 * ((wp v - 8) / 4) + 32 * rr < r) :
    ∃ m0 m1 r2, m0 < m1 ∧ m1 ≤ r2 ∧ r2 < (W.runs v).length ∧ W.Past v r2 ∧ W.pc v m0 = testAt second rr ∧ W.pc v (m0 + 1) = testAt second rr + 1 ∧ W.pc v m1 = (if rr = 2 then roundEnd second else testAt second (rr + 1)) ∧ W.pc v r2 = 3436 ∧ ∀ x, m0 ≤ x → x ≤ r2 → W.rnd v x = n + 1 := by
  have S := F.totals.toSums
  obtain ⟨r1, r2, a1, a2, a3, a4, a5, a6⟩ := World.gone_through F hj (kind_pos own second) (v := v) ⟨by omega, by omega⟩ hv
  rw [World.epi_lp hw] at a4 a5
  have T := W.way v
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9⟩ := rounds_ok
  have f0 : W.pc v (r1 + 1) = 3437 := by
    rcases T.goes (i := r1) (by omega) with h | ⟨h, -⟩
    · exact (T.goes_len (i := r1 + 1) (by omega) h).elim
    · rw [show (W.st v r1).pc = 3436 from a4] at h
      exact List.mem_singleton.1 (by rwa [show Warp.succs 3436 (line 3436).1 (line 3436).2 = [3437] by decide +kernel] at h)
  -- the kind where the way parts
  have parts : ∀ {x}, r1 < x → x < r2 → ∀ {p}, W.pc v x = p → p = 3441 ∨ p = 3477 → W.pc v (x + 1) = kindTo (kindOf own second) p := fun {x} x1 x2 {p} x3 x4 => by
    obtain ⟨n', d1, d2⟩ := kind_here hw (show x < (W.runs v).length by omega) (a3.mono x2.le) (by omega)
    rw [a6 x x1 x2.le] at d1
    obtain rfl : n' = n := by omega
    exact kind_next hw (by omega) (a3.mono x2.le) x3 x4 (post_pair S hj.1 d2 hv.symm).symm (by cases own <;> cases second <;> decide)
  have ne : ∀ {x}, x ≤ r2 → W.pc v x ≠ 3436 → x + 1 ≤ r2 := fun {x} h1 h2 => by
    rcases Nat.lt_or_eq_of_le h1 with h | rfl
    · exact h
    · exact absurd a5 h2
  have tells : ∀ {p c a H E : Nat} {bb : Bool}, (p, c, a, bb, H, E) ∈ Epi.testL → ∀ {x}, r1 < x → x < r2 → W.pc v x = p → 96 * ((wp v - 8) / 4) + c < r → W.pc v (x + 1) = H := fun {p c a H E bb} h1 {x} x1 x2 h2 h3 => by
    obtain ⟨n', r', d1, d2, d3⟩ := Epi.test_says S h1 (show x < (W.runs v).length by omega) (a3.mono (by omega)) hw h2
    rw [a6 x x1 (by omega)] at d1
    obtain rfl : n' = n := by omega
    obtain rfl := post_pair S d2 h5 hv
    exact d3.2 h3
  have step : ∀ {x K A R}, r1 < x → x ≤ r2 → W.pc v x = A → A ≠ 3436 → ontoOk A K 3436 R [] = true → ∃ m, x < m ∧ m ≤ r2 ∧ W.pc v m = K := fun {x K A R} x1 x2 x3 x4 ok => by
    obtain ⟨m, g1, g2, g3, -⟩ := onto ok x3 a2 a5 x2 (fun _ _ _ _ h => by cases h)
    exact ⟨m, g1, g2, g3⟩
  -- to the first test
  obtain ⟨m, g1, g2, g3⟩ : ∃ m, r1 < m ∧ m ≤ r2 ∧ W.pc v m = testAt second 0 := by
    cases second
    · obtain ⟨m, g1, g2, g3, -⟩ := onto o1 f0 a2 a5 a1 (fun x x1 x2 e he h6 => by
        have h7 := parts (x := x) (by omega) (by omega) h6 (by simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> simp)
        rw [h7]; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> cases own <;> decide)
      exact ⟨m, by omega, g2, g3⟩
    · obtain ⟨m, g1, g2, g3, -⟩ := onto o2 f0 a2 a5 a1 (fun x x1 x2 e he h6 => by
        have h7 := parts (x := x) (by omega) (by omega) h6 (by simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> simp)
        rw [h7]; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> cases own <;> decide)
      obtain ⟨m', q1, q2, q3⟩ := step (by omega) g2 g3 (by decide) o3
      exact ⟨m', by omega, q2, q3⟩
  have fin : ∀ {m m1 rr}, r1 < m → m < m1 → m1 ≤ r2 → W.pc v m = testAt second rr → W.pc v (m + 1) = testAt second rr + 1 → W.pc v m1 = (if rr = 2 then roundEnd second else testAt second (rr + 1)) →
      ∃ m0 m1 r2, m0 < m1 ∧ m1 ≤ r2 ∧ r2 < (W.runs v).length ∧ W.Past v r2 ∧ W.pc v m0 = testAt second rr ∧ W.pc v (m0 + 1) = testAt second rr + 1 ∧ W.pc v m1 = (if rr = 2 then roundEnd second else testAt second (rr + 1)) ∧ W.pc v r2 = 3436 ∧ ∀ x, m0 ≤ x → x ≤ r2 → W.rnd v x = n + 1 := fun {m m1 rr} b1 b2 b3 b4 b5 b6 =>
    ⟨m, m1, r2, b2, b3, a2, a3, b4, b5, b6, a5, fun x x1 x2 => a6 x (by omega) x2⟩
  -- from a test to the next
  have go : ∀ {m rr}, rr < 3 → r1 < m → m ≤ r2 → W.pc v m = testAt second rr → 96 * ((wp v - 8) / 4) + 32 * rr < r → ∃ m1, m < m1 ∧ m1 ≤ r2 ∧ W.pc v (m + 1) = testAt second rr + 1 ∧ W.pc v m1 = (if rr = 2 then roundEnd second else testAt second (rr + 1)) := fun {m rr} b0 b1 b2 b3 b4 => by
    have hne : W.pc v m ≠ 3436 := by rw [b3]; interval_cases rr <;> cases second <;> decide
    have b5 := ne b2 hne
    have e : W.pc v (m + 1) = testAt second rr + 1 := by
      interval_cases rr <;> cases second <;> [exact tells (p := 3504) (c := 0) (a := 0) (bb := false) (H := 3505) (E := 5156) (by decide) b1 b5 b3 b4; exact tells (p := 5214) (c := 0) (a := 0) (bb := false) (H := 5215) (E := 5763) (by decide) b1 b5 b3 b4;
        exact tells (p := 4057) (c := 32) (a := 2) (bb := false) (H := 4058) (E := 5156) (by decide) b1 b5 b3 b4; exact tells (p := 5396) (c := 32) (a := 1) (bb := false) (H := 5397) (E := 5763) (by decide) b1 b5 b3 b4;
        exact tells (p := 4605) (c := 64) (a := 4) (bb := false) (H := 4606) (E := 5156) (by decide) b1 b5 b3 b4; exact tells (p := 5578) (c := 64) (a := 3) (bb := false) (H := 5579) (E := 5763) (by decide) b1 b5 b3 b4]
    have f : ∃ m1, m + 1 < m1 ∧ m1 ≤ r2 ∧ W.pc v m1 = (if rr = 2 then roundEnd second else testAt second (rr + 1)) := by
      interval_cases rr <;> cases second <;> [exact step (by omega) b5 e (by decide) o4; exact step (by omega) b5 e (by decide) o7; exact step (by omega) b5 e (by decide) o5; exact step (by omega) b5 e (by decide) o8; exact step (by omega) b5 e (by decide) o6; exact step (by omega) b5 e (by decide) o9]
    obtain ⟨m1, f1, f2, f3⟩ := f
    exact ⟨m1, by omega, f2, e, f3⟩
  obtain ⟨m1, c1, c2, c3, c4⟩ := go (rr := 0) (by decide) g1 g2 g3 (by omega)
  rcases (by omega : rr = 0 ∨ 1 ≤ rr) with rfl | h1
  · exact fin g1 c1 c2 g3 c3 c4
  obtain ⟨m2, d1, d2, d3, d4⟩ := go (rr := 1) (by decide) (by omega) c2 c4 (by omega)
  rcases (by omega : rr = 1 ∨ rr = 2) with rfl | rfl
  · exact fin (by omega) d1 d2 c4 d3 d4
  obtain ⟨m3, e1, e2, e3, e4⟩ := go (rr := 2) (by decide) (by omega) d2 d4 (by omega)
  exact fin (by omega) e1 e2 d4 e3 e4

/-! ## Ways that a warp does not take -/

/-- A term of the warp and the lane alone. -/
def seatOnly : Term → Bool | .lit _ => true | .var v => Nat.beq v 284 || Nat.beq v 2 | .unary _ x | .part x _ _ | .disp x _ _ => seatOnly x | .binary _ x y => seatOnly x && seatOnly y | .ternary _ x y z => seatOnly x && seatOnly y && seatOnly z
def seatV (w l v : Nat) : Nat := bif Nat.beq v 284 then w else bif Nat.beq v 2 then l else 0
theorem seat_eval {ρ : Valuation} {w l : Nat} (hw : ρ 284 = w) (hl : ρ 2 = l) : ∀ x : Term, seatOnly x = true → x.eval ρ = x.eval (seatV w l)
  | .lit _, _ => rfl
  | .var v, h => by
    simp only [seatOnly, Bool.or_eq_true, Nat.beq_eq] at h
    rcases h with rfl | rfl
    · exact hw
    · exact hl
  | .unary _ x, h | .part x _ _, h | .disp x _ _, h => by simp only [Term.eval, seat_eval hw hl x h]
  | .binary _ x y, h => by
    simp only [seatOnly, Bool.and_eq_true] at h
    simp only [Term.eval, seat_eval hw hl x h.1, seat_eval hw hl y h.2]
  | .ternary _ x y z, h => by
    simp only [seatOnly, Bool.and_eq_true] at h
    simp only [Term.eval, seat_eval hw hl x h.1.1, seat_eval hw hl y h.1.2, seat_eval hw hl z h.2]
/-- Lane `l` of warp `w` does not go from `p` to `q`. -/
def shutE (p q w l : Nat) : Bool := match line p with
  | (some (r, true), .bra z) => !Nat.beq z (p + 1) && Nat.ble 24 p && Nat.blt p 6503 && match look (bankAt p) r with | some c => seatOnly c && (if q = z then Nat.beq (c.eval (seatV w l)) 0 else Nat.beq q (p + 1) && !Nat.beq (c.eval (seatV w l)) 0) | none => false
  | _ => false
theorem not_there {p q : Nat} (h : shutE p q (wp t) (ln t) = true) (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = p) : W.pc t (i + 1) ≠ q := by
  intro hq
  unfold shutE at h
  split at h
  swap
  · cases h
  rename_i r z hl
  simp only [Bool.and_eq_true, Bool.not_eq_true', ble_dec, blt_dec, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hz, h24⟩, h65⟩, h⟩ := h
  have hz : z ≠ p + 1 := fun h => by rw [h, Nat.beq_refl] at hz; cases hz
  split at h
  swap
  · cases h
  rename_i c hc
  rw [Bool.and_eq_true] at h
  have e := seat_eval (ρ := W.ρ t i) (w := wp t) (l := ln t) ((fit hi.le hp (by omega)).1.base 284 rfl) (ln_num hi.le) c h.1
  have hb := took_br hi hpc hl hc
  rw [e] at hb
  have h2 := h.2
  split at h2
  · rename_i hqz
    rw [Nat.beq_eq] at h2
    exact hb.1 (by rw [hq, hqz]; exact hz) h2
  · rename_i hqz
    simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq] at h2
    have := hb.2 (by rw [hq]; exact hqz)
    rw [this] at h2; exact absurd h2.2 (by decide)

/-- For each round: the line behind its test, the line to come to, the lines on the way, and the ways that these warps do not take. -/
def electWay (rr : Nat) : Nat × Nat × List (Nat × Nat) × List (Nat × Nat) := [(3505, 4035, [(3505, 4035)], [(4029, 4045), (4031, 4056)]), (4058, 4594, [(4058, 4577), (4591, 4594)], [(4576, 4577)]), (4606, 5146, [(4606, 5129), (5143, 5146)], [(5128, 5129)])].getD rr (0, 0, [], [])
def scaleWay (rr : Nat) : Nat × Nat × List (Nat × Nat) × List (Nat × Nat) := [(3505, 4055, [(3505, 4030), (4045, 4055)], [(4029, 4030), (4046, 4056)]), (4058, 4589, [(4058, 4589)], [(4576, 4591), (4578, 4604), (4580, 4604)]), (4606, 5141, [(4606, 5141)], [(5128, 5143), (5130, 5156), (5132, 5156)])].getD rr (0, 0, [], [])
def wayOk (x : Nat × Nat × List (Nat × Nat) × List (Nat × Nat)) (ws : List Nat) (Z : Nat) : Bool := ontoOk x.1 x.2.1 Z x.2.2.1 x.2.2.2 && x.2.2.2.all fun e => ws.all fun w => (List.range 32).all fun l => shutE e.1 e.2 w l
/-- The next round's test, or the end of the rounds. -/
def nextAt (second : Bool) (rr : Nat) : Nat := if rr = 2 then roundEnd second else testAt second (rr + 1)
theorem ways_ok : ((List.range 3).all fun rr => wayOk (electWay rr) [8, 12] (nextAt false rr) && wayOk (scaleWay rr) [9, 13] (nextAt false rr)) = true := by decide +kernel
theorem goes_way {x : Nat × Nat × List (Nat × Nat) × List (Nat × Nat)} {ws : List Nat} {Z : Nat} (ok : wayOk x ws Z = true) (hw : wp v ∈ ws) (hA : W.pc v i = x.1) (hj : j < (W.runs v).length) (hp : W.Past v j) (hZ : W.pc v j = Z) (hij : i ≤ j) : ∃ m, i < m ∧ m ≤ j ∧ W.pc v m = x.2.1 := by
  unfold wayOk at ok
  rw [Bool.and_eq_true] at ok
  obtain ⟨m, g1, g2, g3, -⟩ := onto ok.1 hA hj hZ hij fun y y1 y2 e he h4 =>
    not_there (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 ok.2 e he) _ hw) _ (List.mem_range.2 (ln_lt v))) (by omega) (hp.mono y2.le) h4
  exact ⟨m, g1, g2, g3⟩

def copyAt (rr : Nat) : Nat := [4041, 4601, 5153].getD rr 0
theorem vote_ok : ((List.range 3).all fun rr => let K := (electWay rr).2.1; let p := copyAt rr; soleOk K p && straightOk K p && Nat.blt (K + 1) p && Nat.blt p 5160) = true := by decide +kernel

/-- **In a round that has rows one lane of the half's first warp copies them out.** -/
theorem copier (F : Finished W) {c n b s r rr : Nat} (hj : W.Tasked c n (kindOf own false) b s) (hw : wp v = 8 ∨ wp v = 12) (hv : ld v.1 = ld c) (h5 : W.Posted c n 5 r) (hrr : rr < 3) (hr : 96 * ((wp v - 8) / 4) + 32 * rr < r) :
    ∃ u i, Mate u v ∧ i < (W.runs u).length ∧ W.Past u i ∧ W.pc u i = copyAt rr ∧ W.rnd u i = n + 1 := by
  have ok := List.all_eq_true.1 vote_ok rr (List.mem_range.2 hrr)
  simp only [Bool.and_eq_true, blt_dec, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨o1, o2⟩, o7⟩, o8⟩ := ok
  have wo := List.all_eq_true.1 ways_ok rr (List.mem_range.2 hrr)
  rw [Bool.and_eq_true] at wo
  -- the lane that every election of the warp names
  obtain ⟨u, u1, u2, u3⟩ := W.thread v.1.val (wp v) (Epi.chosen v) (W.set.cta v) (W.wp_lt v) (Epi.chosen_lt W.set v)
  have hm : Mate u v := ⟨Fin.ext u1, u2⟩
  obtain ⟨m0, m1, r2, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := enters_round F hj (v := u) (by omega) (by rw [hm.1]; exact hv) h5 hrr (by rw [u2]; exact hr)
  obtain ⟨j, g1, g2, g3⟩ := goes_way (i := m0 + 1) wo.1 (by rw [u2]; simpa using hw) (by rw [a6]; interval_cases rr <;> rfl) (by omega) (a4.mono a2) a7 a1
  have hjr : j < m1 := lt_of_le_of_ne g2 fun h => by rw [h, a7] at g3; interval_cases rr <;> exact absurd g3 (by decide)
  obtain ⟨x, c', a, m', t0, hK, hK1, hne, l1, l2⟩ := sole_lines o1
  have hnext : W.pc u (j + 1) = (electWay rr).2.1 + 1 := by
    rcases (W.way u).goes (i := j) (by omega) with g | ⟨g, -⟩
    · exact ((W.way u).goes_len (i := j + 1) (by omega) g).elim
    · rw [show (W.st u j).pc = _ from g3, hK] at g; exact List.mem_singleton.1 g
  obtain ⟨l, h32, ⟨q, c1, c2⟩, c3, -⟩ := mark (W := W) (t := u) (j := j) (by omega) g3 hnext (W.clean (a4.mono (by omega))) hK hK1 hne l1 l2
  have hl : l = ln u := by
    obtain ⟨q', e1, e2⟩ := Epi.chosen_eq W.set u
    rw [c1] at e1; cases e1
    rw [← c2, ← e2, Epi.chosen_same W hm, u3]
  have go := World.goes_on o1 o2 (I := m1) (by omega) (by rw [a7]; interval_cases rr <;> decide) g3 (by omega) (W.clean (a4.mono (by omega))) (by rw [c3, hl]) o7
  obtain ⟨f1, f2⟩ := go (copyAt rr - (electWay rr).2.1) le_rfl
  have f2 : W.pc u (j + (copyAt rr - (electWay rr).2.1)) = copyAt rr := by rw [f2]; omega
  have hlt : j + (copyAt rr - (electWay rr).2.1) < m1 := lt_of_le_of_ne f1 fun h => by rw [h, a7] at f2; interval_cases rr <;> exact absurd f2 (by decide)
  exact ⟨u, _, hm, by omega, a4.mono (by omega), f2, a9 _ (by omega) (by omega)⟩

def scaleStore (rr : Nat) : Nat := [4055, 4589, 5141].getD rr 0
/-- **And each lane of its second stores a row's scales.** -/
theorem scaler (F : Finished W) {c n b s r rr : Nat} (hj : W.Tasked c n (kindOf own false) b s) (hw : wp v = 9 ∨ wp v = 13) (hv : ld v.1 = ld c) (h5 : W.Posted c n 5 r) (hrr : rr < 3) (hr : 96 * ((wp v - 8) / 4) + 32 * rr < r) :
    ∃ i, i < (W.runs v).length ∧ W.Past v i ∧ W.pc v i = scaleStore rr ∧ W.rnd v i = n + 1 := by
  have wo := List.all_eq_true.1 ways_ok rr (List.mem_range.2 hrr)
  rw [Bool.and_eq_true] at wo
  obtain ⟨m0, m1, r2, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := enters_round F hj (v := v) (by omega) hv h5 hrr hr
  obtain ⟨j, g1, g2, g3⟩ := goes_way (i := m0 + 1) wo.2 (by simpa using hw) (by rw [a6]; interval_cases rr <;> rfl) (by omega) (a4.mono a2) a7 a1
  exact ⟨j, by omega, a4.mono (by omega), by rw [g3]; interval_cases rr <;> rfl, a9 _ (by omega) (by omega)⟩
end Lachesis.MegaMoeEightGpus
