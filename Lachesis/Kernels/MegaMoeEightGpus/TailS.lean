import Kernels.MegaMoeEightGpus.TailR

/-! # A lane's sums, round by round

What a round adds to is what the round before left; so behind the last one each of a lane's 112 numbers is the sum over the row's copies, in their order. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

theorem round_once : ∀ q < tlen, potOk (tab [(0, 286, 0), (1088, 1095, 0), (1102, 1107, 0), (3249, 3256, 0), (3257, 6017, 0), (6017, 6362, 1), (6362, 6483, 0), (6492, 6502, 0)]) [(6016, 1), (6361, -1)] q = true := tab_ok (by decide +kernel)
theorem d6016 : domOk 6016 [(6017, 6367)] = true := by decide +kernel
theorem round_vars : varHeads[255]? = some 6016 := by decide +kernel
/-- The copies of a row whose ballot is `64 + m`, in the order in which they are added. -/
def order (m : Nat) : List Nat := 6 :: places m

/-- What an edge gives, read off a table. -/
theorem edge_has {l : List (Nat × Option Term)} {v : Nat} {u : Term} (h : l.any (fun x => Nat.beq x.1 v && match x.2 with | some t => sameT t u | none => false) = true) : (v, some u) ∈ l := by
  obtain ⟨⟨a, b⟩, h1, h2⟩ := List.any_eq_true.1 h
  rw [Bool.and_eq_true, Nat.beq_eq] at h2
  obtain ⟨h2, h3⟩ := h2
  simp only at h2 h3
  split at h3
  · rename_i t; rw [← h2, ← sameT_eq h3]; exact h1
  · cases h3

namespace World
/-- The copy that round `trnL - 1` has added, at the round's end. -/
def copyIn (W : World k C) (t : Thread k) (i : Nat) : Nat := (order (W.ρ t i 46868 - 64)).getD (trnL W t i - 1 - baseL W t i) 0
/-- **In half row `h` a lane's word for number `z` holds, in each round, the round's copy of `V`, rounded.** -/
def Holds_ (W : World k C) (t : Thread k) (h z : Nat) (V : Nat → Nat) : Prop :=
  ∀ i < (W.runs t).length, W.Past t i → W.pc t i = 6365 → W.ρ t i 164000 = h → ∃ a < 2 ^ 16, Narrow (V (copyIn W t i)) a ∧ bits (W.ρ t i (halfW z)) (16 * (z % 2)) 16 = a

/-- What a round's last line finds: the round's sum, from the one before. -/
theorem round_adds {t : Thread k} {i h z : Nat} {V : Nat → Nat} (H : Holds_ W t h z V) (hz : z < 112) (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 6365) (hh : W.ρ t i 164000 = h) {l : List Nat} (IH : Added (l.map V) (W.ρ t i (165391 - z))) :
    Added ((l ++ [copyIn W t i]).map V) (W.ρ t i (ans (halfA z) 0)) := by
  obtain ⟨a, ha, h1, h2⟩ := H i hi hp hpc hh
  have h8 := List.all_eq_true.1 half_adds z (List.mem_range.2 hz)
  rw [Bool.and_eq_true] at h8
  have g1 := op_gave h8.1 hi hp hpc
  have g2 := op_gave h8.2 hi hp hpc
  simp only [Term.eval, List.map_cons, List.map_nil] at g1 g2
  rw [List.map_append]
  refine .snoc IH h1 (Num.plus_is ha ?_ g2)
  rw [← h2]; exact g1

theorem lastCnt_kept {st : Nat → State} {K K' i j : Nat} (hij : i ≤ j) (h : ∀ m, i ≤ m → m < j → (st m).pc ≠ K) : lastCnt st K K' j = lastCnt st K K' i := by
  induction j with
  | zero => rw [show i = 0 by omega]
  | succ j ih =>
    rcases Nat.lt_or_eq_of_le hij with h1 | rfl
    · simp only [lastCnt, h j (by omega) (by omega), ite_false]; exact ih (by omega) fun m h2 h3 => h m h2 (by omega)
    · rfl
/-- Between two of its records behind the ballot, with no new half row between, a lane is at the same one, with the same ballot. -/
theorem row_kept {t : Thread k} {i j : Nat} (hij : i ≤ j) (hj : j ≤ (W.runs t).length) (h : ∀ m, i ≤ m → m ≤ j → 5847 ≤ W.pc t m ∧ W.pc t m < 6483) : W.ρ t j 164000 = W.ρ t i 164000 ∧ W.ρ t j 46868 = W.ρ t i 46868 ∧ baseL W t j = baseL W t i := by
  have T := W.way t
  refine ⟨T.hold (H := 5835) (v := 164000) (fun q hq ho => ?_) (by decide) hij hj fun m a b => ?_, T.hold_ans (K := 5846) (k := 0) (by decide) (by decide) hij hj fun m a b => ?_, lastCnt_kept hij fun m a b => ?_⟩
  · have := List.all_eq_true.1 own5835 q (List.mem_range.2 hq)
    rw [ho] at this; simpa using this
  all_goals have := h m (by omega) (by omega); change W.pc t m ≠ _; omega
theorem sum_kept {t : Thread k} {i j z : Nat} (hz : z < 112) (hij : i ≤ j) (hj : j ≤ (W.runs t).length) (h : ∀ m, i < m → m ≤ j → W.pc t m ≠ 6016) : W.ρ t j (165391 - z) = W.ρ t i (165391 - z) := by
  refine (W.way t).hold (H := 6016) (fun q hq ho => ?_) (by omega) hij hj h
  have h1 := own_head ho hq
  unfold headOfVar at h1
  rw [show (165391 - z - 100000) / 256 = 255 by omega, round_vars] at h1
  exact (Option.some.inj h1).symm

/-- **A round, from its beginning**: at its last test a lane has added one more copy. -/
theorem round_sum {t : Thread k} {h z : Nat} {V : Nat → Nat} (H : Holds_ W t h z V) (hz : z < 112) {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 6365) (hh : W.ρ t i 164000 = h)
    (IH : ∀ j < i, W.pc t j = 6016 → W.ρ t j 164000 = h → Added (((order (W.ρ t j 46868 - 64)).take (trnL W t j - baseL W t j)).map V) (W.ρ t j (165391 - z))) :
    Added (((order (W.ρ t i 46868 - 64)).take (trnL W t i - baseL W t i)).map V) (W.ρ t i (ans (halfA z) 0)) := by
  have T := W.way t
  obtain ⟨j0, j1, j2, j3⟩ := T.since_dom d6016 hi.le (by rw [show (W.st t i).pc = 6365 from hpc]; decide) (by rw [show (W.st t i).pc = 6365 from hpc]; decide)
  have j2 : W.pc t j0 = 6016 := j2
  have j3 : ∀ m, j0 < m → m ≤ i → 6017 ≤ W.pc t m ∧ W.pc t m < 6367 := fun m a b => by
    have := j3 m a b
    change within _ (W.pc t m) = true at this
    simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at this; omega
  obtain ⟨e1, e2, e3⟩ := row_kept (W := W) j1.le hi.le fun m a b => by
    rcases Nat.eq_or_lt_of_le a with rfl | a
    · omega
    · have := j3 m a b; omega
  have h1 := IH j0 j1 j2 (e1.symm.trans hh)
  rw [← sum_kept hz j1.le hi.le fun m a b => by have := j3 m a b; omega] at h1
  have h2 := round_adds H hz hi hp hpc hh h1
  -- one round more
  have c0 := T.pot round_once (i := j0) (by omega) (a := 0) (by rw [show (W.st t j0).pc = 6016 from j2]; decide) (by rw [show (W.st t j0).pc = 6016 from j2]; decide +kernel)
  have c1 := T.pot round_once (i := i) hi.le (a := 0) (by rw [show (W.st t i).pc = 6365 from hpc]; decide) (by rw [show (W.st t i).pc = 6365 from hpc]; decide +kernel)
  simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at c0 c1
  have c2 : cnt (W.st t) 6016 (j0 + 1) = cnt (W.st t) 6016 j0 + 1 := by simp only [cnt, show (W.st t j0).pc = 6016 from j2, ite_true]
  have c3 : cnt (W.st t) 6016 (j0 + 1) = cnt (W.st t) 6016 i := T.cnt_same (by omega) fun m a b => by have := j3 m (by omega) (by omega); change W.pc t m ≠ _; omega
  have c4 : trnL W t i = trnL W t j0 + 1 := by unfold trnL; omega
  obtain ⟨f1, f2⟩ : baseL W t j0 ≤ trnL W t j0 ∧ trnL W t j0 - baseL W t j0 ≤ (places (W.ρ t j0 46868 - 64)).length := by
    rcases late_is (W := W) (t := t) (i := j0) (by omega) (hp.mono j1.le) with h | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h, -, -, T⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ <;> first | exact ⟨T.2.2.1, T.2.2.2.1⟩ | (exfalso; omega)
  have key : (order (W.ρ t i 46868 - 64)).take (trnL W t i - baseL W t i) = (order (W.ρ t j0 46868 - 64)).take (trnL W t j0 - baseL W t j0) ++ [copyIn W t i] := by
    unfold copyIn
    rw [e2, e3, c4, show trnL W t j0 + 1 - baseL W t j0 = trnL W t j0 - baseL W t j0 + 1 by omega, show trnL W t j0 + 1 - 1 - baseL W t j0 = trnL W t j0 - baseL W t j0 by omega, List.take_succ, List.getD_eq_getElem?_getD]
    congr 1
    have : trnL W t j0 - baseL W t j0 < (order (W.ρ t j0 46868 - 64)).length := by unfold order; rw [List.length_cons]; omega
    rw [List.getElem?_eq_getElem this]; rfl
  rw [key]; exact h2

/-- **The sums at a round's beginning.** -/
theorem sums_at {t : Thread k} {h z : Nat} {V : Nat → Nat} (H : Holds_ W t h z V) (hz : z < 112) {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 6016) (hh : W.ρ t i 164000 = h) :
    Added (((order (W.ρ t i 46868 - 64)).take (trnL W t i - baseL W t i)).map V) (W.ρ t i (165391 - z)) := by
  refine head_inv W (R := fun i => W.Past t i → W.ρ t i 164000 = h → Added (((order (W.ρ t i 46868 - 64)).take (trnL W t i - baseL W t i)).map V) (W.ρ t i (165391 - z))) (by decide) (by decide) (by decide +kernel) (fun j hj hq hpr ih hp hh => ?_) hi hpc hp hh
  have hpj := hp.mono (Nat.le_succ j)
  obtain ⟨-, -, -, -, t5⟩ := tail_heads
  rw [t5] at hpr
  have n1 := List.all_eq_true.1 half_next z (List.mem_range.2 hz)
  simp only [Bool.and_eq_true] at n1
  have hpr : W.pc t j = 6015 ∨ W.pc t j = 6366 := by simpa using hpr
  obtain ⟨e1, e2, e3⟩ := row_kept (W := W) (i := j) (j := j + 1) (Nat.le_succ j) hj fun m a b => by
    rcases Nat.eq_or_lt_of_le a with rfl | a
    · omega
    · rw [show m = j + 1 by omega]; omega
  obtain ⟨c1, -⟩ := late_counts (W := W) (t := t) (i := j)
  rcases hpr with h1 | h1
  · rw [edge_far W hj h1 hq rfl (edge_has n1.2) rfl]
    have : trnL W t (j + 1) - baseL W t (j + 1) = 0 := by
      have := late_is hj.le hpj
      rcases this with h | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h, -, -, h3⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ <;> omega
    rw [this]; exact .nil
  · rw [edge_far W hj h1 hq rfl (edge_has n1.1.2) (by simp only [Term.avoids, Bool.or_eq_true, blt_dec, ble_dec, decide_eq_true_eq]; left; unfold ans halfA; omega)]
    obtain ⟨g0, g1, g2, g3⟩ := (W.way t).at_ (p := 6366) (q := 6365) hj.le h1 (by decide) (by rw [tail_heads.2.1]; decide) (by decide)
    obtain ⟨i5, rfl⟩ : ∃ i5, j = i5 + 1 := ⟨j - 1, by omega⟩
    have g1 : W.pc t i5 = 6365 := g1
    have hi5 : i5 < (W.runs t).length := by omega
    obtain ⟨e1', e2', e3'⟩ := row_kept (W := W) (i := i5) (j := i5 + 1) (Nat.le_succ i5) hj.le fun m a b => by
      rcases Nat.eq_or_lt_of_le a with rfl | a
      · omega
      · rw [show m = i5 + 1 by omega]; omega
    obtain ⟨c2, -⟩ := late_counts (W := W) (t := t) (i := i5)
    have key := round_sum H hz hi5 (hpj.mono (Nat.le_succ i5)) g1 (by rw [← e1', ← e1]; exact hh) fun m a b c => ih m (by omega) b (hpj.mono (by omega)) c
    simp only [Term.eval]
    rw [e2, e3, e2', e3', show trnL W t (i5 + 1 + 1) = trnL W t i5 by omega, keep_ans W hi5 (by unfold ans halfA; omega) (by rw [g1]; unfold ans halfA; omega)]
    exact key

/-- **What a store of the last part has**: of each of its numbers the sum over the row's copies, narrowed. -/
theorem store_sum {t : Thread k} {h : Nat} {V : Nat → Nat} {i n q g : Nat} (H : Holds_ W t h (8 * n + 2 * q + g) V) (hi : i < (W.runs t).length) (hp : W.Past t i) (hh : W.ρ t i 164000 = h) (hn : outLs[n]? = some (W.pc t i)) (hq : q < 4) (hg : g < 2) :
    ∃ s, Added ((order (W.ρ t i 46868 - 64)).map V) s ∧ Narrow s (bits (W.ρ t i (ans (wordL n q) 0)) (16 * g) 16) := by
  have hn14 : n < 14 := (List.getElem?_eq_some_iff.1 hn).1
  have hc := List.mem_of_getElem? hn
  have hr := (by decide : ∀ p ∈ outLs, 6367 < p ∧ p < 6483) _ hc
  obtain ⟨-, -, t3, t4, -⟩ := tail_heads
  have h1 := List.all_eq_true.1 t3 _ hc
  rw [Nat.beq_eq] at h1
  have h2 := List.all_eq_true.1 (List.all_eq_true.1 tail_words n (List.mem_range.2 hn14)) q (List.mem_range.2 hq)
  rw [show outLs.getD n 0 = W.pc t i by rw [List.getD_eq_getElem?_getD, hn]; rfl] at h2
  have h3 := Num.narrow_two (op_gave h2 hi hp rfl) hg
  obtain ⟨m1, h4⟩ := at_head W hi.le rfl (by unfold len; omega) h1 hr.1
  obtain ⟨m, hm⟩ := stepped m1 (by decide) (by decide)
  have hml : m < (W.runs t).length := by omega
  rw [hm] at m1 h4
  have hpm : W.Past t (m + 1) := hp.mono (by omega)
  have e0 : Num.sel g (Term.eval (W.ρ t i) (.var (166160 - 8 * n - 2 * q))) (Term.eval (W.ρ t i) (.var (166159 - 8 * n - 2 * q))) = W.ρ t (m + 1) (166160 - (8 * n + 2 * q + g)) := by
    simp only [Term.eval]
    obtain rfl | rfl : g = 0 ∨ g = 1 := by omega
    · exact (h4 _ (.inl (by omega))).trans (by rw [show 166160 - 8 * n - 2 * q = 166160 - (8 * n + 2 * q + 0) by omega])
    · exact (h4 _ (.inl (by omega))).trans (by rw [show 166159 - 8 * n - 2 * q = 166160 - (8 * n + 2 * q + 1) by omega])
  rw [e0] at h3
  refine ⟨_, ?_, h3⟩
  have hz : 8 * n + 2 * q + g < 112 := by omega
  generalize 8 * n + 2 * q + g = z at H hz h3 ⊢
  have h5 := came_from W hml m1 (by decide) (by decide) (by decide +kernel)
  rw [t4] at h5
  have h5 : W.pc t m = 6011 ∨ W.pc t m = 6365 := by simpa using h5
  obtain ⟨e1, e2, e3⟩ := row_kept (W := W) (i := m) (j := i) (by omega) hi.le fun x a b => by
    rcases Nat.eq_or_lt_of_le a with rfl | a
    · omega
    · have := (W.way t).stretch hi.le rfl (by change W.pc t i < len; unfold len; omega)
      have h6 := this.2 (i - x) (by rw [show headOf (W.st t i).pc = 6367 from h1]; change i - x ≤ W.pc t i - 6367; omega)
      rw [show i - (i - x) = x by omega] at h6
      have h6 : W.pc t x = W.pc t i - (i - x) := h6
      omega
  have c1 := (late_counts (W := W) (t := t) (i := m)).1
  have L := late_is (W := W) (i := m + 1) hml hpm
  have hdone : trnL W t (m + 1) = baseL W t (m + 1) + (places (W.ρ t (m + 1) 46868 - 64)).length + 1 ∧ callL W t (m + 1) = trnL W t (m + 1) := by
    rcases L with h | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h, h1, -, -, h3⟩ <;> first | exact ⟨h3, h1⟩ | (exfalso; omega)
  have c2 := (late_counts (W := W) (t := t) (i := m)).2.1
  have h6 : W.pc t m = 6365 := h5.resolve_left fun h => by
    have := ask_zero hml.le (hpm.mono (Nat.le_succ m)) (by omega); omega
  have n1 := List.all_eq_true.1 half_next z (List.mem_range.2 hz)
  simp only [Bool.and_eq_true] at n1
  rw [edge_far W hml h6 m1 rfl (edge_has n1.1.1) (by simp only [Term.avoids, Bool.or_eq_true, blt_dec, ble_dec, decide_eq_true_eq]; left; unfold ans halfA; omega)]
  have key := round_sum H hz hml (hpm.mono (Nat.le_succ m)) h6 (e1.symm.trans hh) fun j a b c => sums_at H hz (by omega) (hpm.mono (by omega)) b c
  obtain ⟨-, e2', e3'⟩ := row_kept (W := W) (i := m) (j := m + 1) (Nat.le_succ m) hml fun x a b => by
    rcases Nat.eq_or_lt_of_le a with rfl | a
    · omega
    · rw [show x = m + 1 by omega]; omega
  have hlen : (order (W.ρ t m 46868 - 64)).length ≤ trnL W t m - baseL W t m := by unfold order; rw [List.length_cons, ← e2', ← e3']; omega
  rw [List.take_of_length_le hlen, ← e2] at key
  exact key
end World
end Lachesis.MegaMoeEightGpus
