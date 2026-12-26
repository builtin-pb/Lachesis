import Kernels.MegaMoeEightGpus.Jobs3

/-! # One task a turn, for both blocks of a pair, and in which order -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Arith Look

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-- The scheduler's loop that gives out tasks of a kind: the shared expert's first products, the experts' products, the shared expert's second ones, and the end. -/
def phase (kd : Nat) : Nat := if kd = 3 then 0 else if kd = 1 ∨ kd = 2 then 1 else if kd = 4 then 2 else 3

theorem row_one {p : Nat} {T T' : List Term} (a : (p, T) ∈ taskT8) (b : (p, T') ∈ taskT8) : T = T' := by
  simp only [taskT8, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at a b
  rcases a with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases b with ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨b, rfl⟩ <;> first | rfl | cases b
theorem row_len {p : Nat} {T : List Term} (h : (p, T) ∈ taskT8) : T.length = 8 := by
  simp only [taskT8, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl

namespace World
/-- **Whoever is told of turn `n` is told of one task, or of the end**: from where the scheduler stood. -/
theorem told_is (S : Sums W) {c n x y : Nat} {u : Thread k} {iu : Nat} (h : W.Told8 c n x y u iu) : x < 8 ∧ ∃ T, (W.pc u iu, T) ∈ taskT8 ∧ y = W.wordsAt u iu T x ∧ ((W.Ends3 u iu ∧ ∀ x < 8, W.wordsAt u iu T x = 0) ∨ ∃ kd b s, W.Tells1 u iu T kd b s) := by
  obtain ⟨h1, h2, -, -, -, -, T, tm, h3, h4, h5⟩ := h
  exact ⟨row_len h3 ▸ (List.getElem?_eq_some_iff.1 h4).1, T, h3, by rw [h5, wordsAt, h4]; rfl, stands_at S h1 h2 h3⟩

/-- The three loops' good tickets, one after another. -/
theorem won_len (u : Thread k) (i : Nat) : (W.won u i).length = (goods (sharedBlks k) (W.tickets u 0 i)).length + ((goods (expertBlks k C) (W.tickets u 1 i)).length + (goods (sharedBlks k) (W.tickets u 2 i)).length) := by simp [won]
theorem goods_pre {B : Nat} {l l' : List Draw} (h : l <+: l') : goods B l <+: goods B l' := h.filter _

/-- Mates that have got as many tasks have got the same. -/
theorem won_same {u v : Thread k} (hm : Mate u v) {i j : Nat} (hi : i ≤ (W.runs u).length) (hj : j ≤ (W.runs v).length) (hp : W.Past u i) (hp' : W.Past v j) (h : (W.won u i).length = (W.won v j).length) : W.won u i = W.won v j := by
  have key : ∀ {u v : Thread k} {i j : Nat}, Mate u v → i ≤ (W.runs u).length → j ≤ (W.runs v).length → W.Past u i → W.Past v j → (W.won u i).length = (W.won v j).length → (W.st u i).meets ≤ (W.st v j).meets → W.won u i = W.won v j := fun {u v i j} hm hi hj hp hp' h hle => by
    have p0 := goods_pre (B := sharedBlks k) (tickets_order (m := 0) hm hi hj hp hp' hle)
    have p1 := goods_pre (B := expertBlks k C) (tickets_order (m := 1) hm hi hj hp hp' hle)
    have p2 := goods_pre (B := sharedBlks k) (tickets_order (m := 2) hm hi hj hp hp' hle)
    rw [won_len, won_len] at h
    have l0 := p0.length_le; have l1 := p1.length_le; have l2 := p2.length_le
    unfold won
    rw [p0.eq_of_length (by omega), p1.eq_of_length (by omega), p2.eq_of_length (by omega)]
  rcases Nat.le_total (W.st u i).meets (W.st v j).meets with h1 | h1
  · exact key hm hi hj hp hp' h h1
  · exact (key ⟨hm.1.symm, hm.2.symm⟩ hj hi hp' hp h.symm h1).symm
theorem won_le {u v : Thread k} (hm : Mate u v) {i j : Nat} (hi : i ≤ (W.runs u).length) (hj : j ≤ (W.runs v).length) (hp : W.Past u i) (hp' : W.Past v j) (h : (W.st u i).meets ≤ (W.st v j).meets) : (W.won u i).length ≤ (W.won v j).length := by
  have p0 := (goods_pre (B := sharedBlks k) (tickets_order (m := 0) hm hi hj hp hp' h)).length_le
  have p1 := (goods_pre (B := expertBlks k C) (tickets_order (m := 1) hm hi hj hp hp' h)).length_le
  have p2 := (goods_pre (B := sharedBlks k) (tickets_order (m := 2) hm hi hj hp hp' h)).length_le
  rw [won_len, won_len]; omega

/-- Mates tell one task in one turn. -/
theorem tells_same {u v : Thread k} (hm : Mate u v) {i j : Nat} (hi : i < (W.runs u).length) (hj : j < (W.runs v).length) (hp : W.Past u i) (hp' : W.Past v j) (hn : W.tn u i = W.tn v j) {T T' : List Term} {kd b s kd' b' s' : Nat} (h : W.Tells1 u i T kd b s) (h' : W.Tells1 v j T' kd' b' s') : kd = kd' ∧ b = b' ∧ s = s' := by
  obtain ⟨l, h1, h2⟩ := h.got
  obtain ⟨l', h1', h2'⟩ := h'.got
  have h3 := won_same hm hi.le hj.le hp hp' (by rw [h1, h1', List.length_append, List.length_append, h2, h2', hn]; rfl)
  rw [h1, h1'] at h3
  simpa using List.append_inj_right' h3 rfl
/-- **One tells no task where its mate tells the end.** -/
theorem no_end {u v : Thread k} (hm : Mate u v) {i j : Nat} (hi : i < (W.runs u).length) (hj : j < (W.runs v).length) (hp : W.Past u i) (hp' : W.Past v j) (hn : W.tn u i = W.tn v j) {T : List Term} {kd b s : Nat} (h : W.Ends3 u i) (h' : W.Tells1 v j T kd b s) : False := by
  obtain ⟨l, h1, h2⟩ := h'.got
  have hl : (W.won v j).length = (W.won u i).length + 1 := by rw [h1, List.length_append, h2, h.count, hn]; rfl
  rcases Nat.le_total (W.st u i).meets (W.st v j).meets with h3 | h3
  · -- the ticket that ended the loop would be in the other's list
    have hh : home u = home v := by unfold home; rw [hm.1]
    have hf := h'.fresh
    have go : ∀ {m two : _}, m = loopOf kd → two = decide (kd ≠ 3) → (∃ x ∈ W.tickets u m i, x.1 = two ∧ Bad (blksOf k C m) (home u) x) → False := fun {m two} e1 e2 ⟨x, a1, a2, a3⟩ => by
      subst e1
      exact hf x ((tickets_order hm hi.le hj.le hp hp' h3).subset a1) (a2.trans e2) (by rw [← hh]; exact a3)
    obtain ⟨o0, o1, o2⟩ := h.out
    rcases h'.at_ with ⟨rfl, -⟩ | ⟨h4, -⟩ | ⟨rfl, -⟩
    · exact go (m := 0) (two := false) rfl rfl o0.spoilt
    · rcases h4 with rfl | rfl <;> exact go (m := 1) (two := true) rfl rfl o1.spoilt
    · exact go (m := 2) (two := true) rfl rfl o2.spoilt
  · have := won_le ⟨hm.1.symm, hm.2.symm⟩ hj.le hi.le hp' hp h3
    omega

theorem pair_lane {c c' n n' x x' y y' : Nat} {u u' : Thread k} {iu iu' : Nat} (h : W.Told8 c n x y u iu) (h' : W.Told8 c' n' x' y' u' iu') (hc : ld c = ld c') : Mate u u' :=
  ⟨Fin.ext (h.2.2.2.1.trans (hc.trans h'.2.2.2.1.symm)), h.2.2.2.2.1.trans h'.2.2.2.2.1.symm⟩
/-- Both blocks of a pair are told one task. -/
theorem post_pair (S : Sums W) {c c' n x y y' : Nat} (h : W.Posted c n x y) (h' : W.Posted c' n x y') (hc : ld c = ld c') : y = y' := by
  obtain ⟨u, iu, h⟩ := h
  obtain ⟨u', iu', h'⟩ := h'
  have hm := pair_lane h h' hc
  have hn : W.tn u iu = W.tn u' iu' := h.2.2.2.2.2.1.trans h'.2.2.2.2.2.1.symm
  obtain ⟨hx, T, a1, a2, a3⟩ := told_is S h
  obtain ⟨-, T', b1, b2, b3⟩ := told_is S h'
  rcases a3 with ⟨a3, a4⟩ | ⟨kd, b, s, a3⟩ <;> rcases b3 with ⟨b3, b4⟩ | ⟨kd', b', s', b3⟩
  · rw [a2, b2, a4 x hx, b4 x hx]
  · exact (no_end hm h.1 h'.1 h.2.1 h'.2.1 hn a3 b3).elim
  · exact (no_end ⟨hm.1.symm, hm.2.symm⟩ h'.1 h.1 h'.2.1 h.2.1 hn.symm b3 a3).elim
  · obtain ⟨rfl, rfl, rfl⟩ := tells_same hm h.1 h'.1 h.2.1 h'.2.1 hn a3 b3
    rw [a2, b2]; exact a3.words.one b3.words a3.is_.kinds x hx

/-- **What is told of a turn that has a task**: one standing, one row of the table, one task. -/
theorem job_at (S : Sums W) {c n kd : Nat} (h : W.Posted c n 0 kd) (hk : kd ≠ 0) : ∃ (u : Thread k) (iu : Nat) (T : List Term) (b s : Nat), W.Told8 c n 0 kd u iu ∧ W.Tells1 u iu T kd b s ∧ ∀ {x y}, W.Posted c n x y → y = W.wordsAt u iu T x := by
  obtain ⟨u, iu, h⟩ := h
  obtain ⟨-, T, a1, a2, a3⟩ := told_is S h
  rcases a3 with ⟨-, a4⟩ | ⟨kd', b, s, a3⟩
  · rw [a4 0 (by decide)] at a2; exact absurd a2 hk
  · obtain rfl : kd = kd' := a2.trans a3.words.kind
    refine ⟨u, iu, T, b, s, h, a3, fun {x y} ⟨u', iu', h'⟩ => ?_⟩
    obtain ⟨rfl, rfl⟩ := told_one h h'
    obtain ⟨-, T', b1, b2, -⟩ := told_is S h'
    rw [b2, row_one b1 a1]
/-- So a task told is what its standing tells. -/
theorem task_at (S : Sums W) {c n kd b s : Nat} (h : W.Tasked c n kd b s) (hk : kd ≠ 0) : ∃ (u : Thread k) (iu : Nat) (T : List Term), W.Told8 c n 0 kd u iu ∧ W.Tells1 u iu T kd b s := by
  obtain ⟨u, iu, T, b', s', h1, h2, h3⟩ := job_at S h.1 hk
  obtain rfl : b = b' := (h3 h.2.1).trans h2.words.tile
  obtain rfl : s = s' := (h3 h.2.2).trans h2.words.slice
  exact ⟨u, iu, T, h1, h2⟩

/-- A task's block is one of its expert's, and its rows are what that block holds. -/
theorem post_words (S : Sums W) {c n kd e q b r : Nat} (h0 : W.Posted c n 0 kd) (hk : kd = 1 ∨ kd = 2) (h1 : W.Posted c n 1 e) (h2 : W.Posted c n 2 q) (h4 : W.Posted c n 4 b) (h5 : W.Posted c n 5 r) :
    e < 48 ∧ q < Arith.blk (rowsFor k C e) ∧ b = blocksTo k C e + q ∧ r = Arith.tall (rowsFor k C e) q := by
  obtain ⟨u, iu, T, b', s', -, a2, a3⟩ := job_at S h0 (by omega)
  have := a2.words.experts hk
  rw [← a3 h1, ← a3 h2, ← a3 h5, ← a2.words.tile, ← a3 h4] at this; exact this
/-- So of the shared expert, whose rows lie as the rank's tokens do. -/
theorem post_shared (S : Sums W) {c n kd e q b r : Nat} (h0 : W.Posted c n 0 kd) (hk : kd = 3 ∨ kd = 4) (h1 : W.Posted c n 1 e) (h2 : W.Posted c n 2 q) (h4 : W.Posted c n 4 b) (h5 : W.Posted c n 5 r) : e = 0 ∧ q = b ∧ b < Arith.blk k.rows ∧ r = min (k.rows - 192 * b) 192 := by
  obtain ⟨u, iu, T, b', s', -, a2, a3⟩ := job_at S h0 (by omega)
  have h := a2.words.shared hk
  have hi := a2.is_
  have e := (a3 h4).trans a2.words.tile
  rw [← a3 h1, ← a3 h2, ← a3 h5, ← e] at h
  rw [← e] at hi
  unfold Is at hi
  exact ⟨h.1, h.2.1, by omega, h.2.2⟩
/-- The matrix's rows and columns that a task is told with. -/
theorem post_sizes (S : Sums W) {c n kd x y : Nat} (h0 : W.Posted c n 0 kd) (h6 : W.Posted c n 6 x) (h7 : W.Posted c n 7 y) : (kd = 1 ∨ kd = 3 → x = 6144 ∧ y = 7168) ∧ (kd = 2 ∨ kd = 4 → x = 7168 ∧ y = 3072) := by
  by_cases hk : kd = 0
  · omega
  obtain ⟨u, iu, T, b', s', -, a2, a3⟩ := job_at S h0 hk
  have h := a2.words.sizes
  rwa [← a3 h6, ← a3 h7] at h
/-- A told task is one of those there are, or the end. -/
theorem job_is (S : Sums W) {c n kd b s : Nat} (h : W.Tasked c n kd b s) (hk : kd ≠ 0) : Is k C kd b s := by
  obtain ⟨u, iu, T, -, h2⟩ := task_at S h hk; exact h2.is_

theorem behind_end : onceOk len [3229] [(3230, 3249), (6486, 6487)] = true := by decide +kernel
/-- **A pair gets the shared expert's first products first, then the experts' tasks, then the shared expert's second products, then the end.** -/
theorem job_order (S : Sums W) {c n n' kd kd' : Nat} (h : W.Posted c n 0 kd) (h' : W.Posted c n' 0 kd') (hn : n < n') : phase kd ≤ phase kd' ∧ kd ≠ 0 := by
  obtain ⟨u, iu, h⟩ := h
  obtain ⟨v, iv, h'⟩ := h'
  have hm := pair_lane h h' rfl
  obtain rfl : u = v := Prod.ext hm.1 (Fin.ext (by have a := h.2.2.1; have b := h'.2.2.1; have e := hm.2; have := congrArg Fin.val hm.1; unfold wp at e; unfold ln at a b; rw [this] at a; omega))
  have T := W.way u
  have hlt : iu < iv := by
    by_contra hc
    have := turns_mono (st := W.st u) (fl := schedTurns) (Nat.le_of_not_lt hc)
    have a := h.2.2.2.2.2.1; have b := h'.2.2.2.2.2.1
    unfold World.tn at a b; omega
  obtain ⟨-, T1, a1, a2, a3⟩ := told_is S h
  obtain ⟨-, T2, b1, b2, b3⟩ := told_is S h'
  -- whether a loop has begun
  have begun : ∀ {H : Nat} {a : List (Nat × Nat × Int)} {D : List (Nat × Nat)}, (∀ q < tlen, potOk (tab a) [(H, 1)] q = true) → domOk H D = true → within D (W.pc u iu) = true → W.pc u iu < tlen → W.pc u iv < tlen → tab a (W.pc u iv) = some 0 → False := fun {H a D} h1 h2 h3 h4 h5 h6 => by
    have h7 := T.dom h2 h.1.le h3 h4
    have h8 := T.cnt_mono (K := H) hlt.le
    have h9 := T.pot h1 h'.1.le (a := 0) h5 h6
    simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h9
    omega
  rcases a3 with ⟨a3, -⟩ | ⟨k1, x1, y1, a3⟩
  · exfalso
    have never : ∀ i ≤ (W.runs u).length, cnt (W.st u) len i = 0 := fun i => by
      induction i with
      | zero => intro _; rfl
      | succ i ih => intro hi; simp only [cnt, ih (by omega)]; rw [ite_eq_right]; exact fun h => by have := T.pc_lt (i := i) (by omega); omega
    have ok := behind_end
    unfold onceOk at ok
    rw [Bool.and_eq_true] at ok
    have hF := List.all_eq_true.1 ok.1 3229 (.head _)
    simp only [Bool.and_eq_true] at hF
    -- behind the end's line only the lines up to the exit
    have key : ∀ d, iu + 1 + d ≤ iv → within [(3230, 3249), (6486, 6487)] (W.pc u (iu + 1 + d)) = true := fun d => by
      induction d with
      | zero =>
        intro hd
        have h1 := (T.goes (i := iu) h.1).resolve_left fun h2 => T.goes_len (i := iu + 1) (by have := h'.1; omega) h2
        rw [show (W.st u iu).pc = 3229 from a3.at_] at h1
        exact List.all_eq_true.1 hF.2 _ h1.1
      | succ d ih =>
        intro hd
        have h1 := (T.goes (i := iu + 1 + d) (by have := h'.1; omega)).resolve_left fun h2 => T.goes_len (i := iu + 1 + d + 1) (by have := h'.1; omega) h2
        have h2 := ih (by omega)
        obtain ⟨⟨a, b⟩, h3, h4⟩ := List.any_eq_true.1 h2
        simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h4
        have h5 := List.all_eq_true.1 (List.all_eq_true.1 ok.2 _ h3) (W.pc u (iu + 1 + d) - a) (List.mem_range.2 (by omega))
        rw [show a + (W.pc u (iu + 1 + d) - a) = W.pc u (iu + 1 + d) by omega, Bool.or_eq_true] at h5
        exact List.all_eq_true.1 (h5.resolve_left fun h6 => by
          have := Nat.eq_of_beq_eq_true h6
          have h7 := T.pc_lt (i := iu + 1 + d) (by have := h'.1; omega)
          have h7 : W.pc u (iu + 1 + d) < len := h7
          omega) _ h1.1
    have h9 := key (iv - (iu + 1)) (by omega)
    rw [show iu + 1 + (iv - (iu + 1)) = iv by omega] at h9
    simp only [taskT8, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at b1
    rcases b1 with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] at h9 <;> revert h9 <;> decide
  · have e1 : kd = k1 := a2.trans a3.words.kind
    subst e1
    refine ⟨?_, by have := a3.is_.kinds; omega⟩
    rcases b3 with ⟨b3, b4⟩ | ⟨k2, x2, y2, b3⟩
    · rw [b2, b4 0 (by decide)]
      have := a3.is_.kinds
      rcases this with rfl | rfl | rfl | rfl <;> decide
    · have e2 : kd' = k2 := b2.trans b3.words.kind
      subst e2
      rcases a3.at_ with ⟨rfl, p1⟩ | ⟨h1, p1⟩ | ⟨rfl, p1⟩ <;> rcases b3.at_ with ⟨rfl, p2⟩ | ⟨h2, p2⟩ | ⟨rfl, p2⟩
      · decide
      · rcases h2 with rfl | rfl <;> decide
      · decide
      · exact (begun sc0 scD (by rw [p1]; decide) (by rw [p1]; decide) (by rw [p2]; decide) (by rw [p2]; decide)).elim
      · rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> decide
      · rcases h1 with rfl | rfl <;> decide
      · exact (begun sd0 sdD (by rw [p1]; decide) (by rw [p1]; decide) (by rw [p2]; decide) (by rw [p2]; decide)).elim
      · exact (begun sd0 sdD (by rw [p1]; decide) (by rw [p1]; decide) (by rw [p2]; decide) (by rw [p2]; decide)).elim
      · decide
end World
end Lachesis.MegaMoeEightGpus
