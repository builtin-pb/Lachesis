import Kernels.MegaMoeEightGpus.LackA
import Kernels.MegaMoeEightGpus.OthersP
import Kernels.MegaMoeEightGpus.Jobs4
import Kernels.MegaMoeEightGpus.Stage

/-! # The end of a loop over tasks: who leaves it, and by which letter -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

/-- Of a loop over tasks: the load of the letter's kind, the branch on it, the first line behind the loop, the lines from there on, and the lines of the loop behind the branch. -/
structure Bye where
  p : Nat
  b : Nat
  X : Nat
  S : List (Nat × Nat)
  D : List (Nat × Nat)
def byeOf (w r : Nat) : Bye := bif Nat.beq w 4 then ⟨1223, 1226, 1227, [(1227, 1288), (6486, 6487)], [(1288, 1450)]⟩ else bif Nat.beq w 5 then ⟨1638, 1641, 6483, [(6483, 6487)], [(1450, 1631), (1642, 1952)]⟩
  else bif Nat.beq w 6 then (bif Nat.beq r 0 then ⟨2101, 2103, 2377, [(2377, 2394), (6486, 6487)], [(1974, 2094), (2104, 2377)]⟩ else ⟨2492, 2494, 2390, [(2390, 2394), (6486, 6487)], [(2394, 2485), (2495, 2626)]⟩)
  else ⟨3438, 3441, 5767, [(5767, 6483), (6486, 6487)], [(3442, 5767), (6492, 6502)]⟩
/-- Of a role: what lies in `R` is come to only from there, or from the branch, to the first line behind the loop or to another as `x` says; and neither the branch nor the wait for a letter is in it. -/
def fromOk (w r : Nat) (R : List (Nat × Nat)) (x : Bool) : Bool := let B := byeOf w r
  (R.all fun (a, z) => Nat.ble z 6503 && (List.range (z - a)).all fun j => Nat.ble 24 (a + j) && (match cutOf (a + j) with | some _ => predT (a + j) | none => [a + j - 1]).all fun p =>
    Nat.ble 24 p && Nat.blt p 6503 && !(roleAt p).testBit (2 * w + r) || !(roleAt (a + j)).testBit (2 * w + r) || within R p || Nat.beq p B.b && (Nat.beq (a + j) B.X == x)) && !within R B.b && !within R (lpOf w r).K
def byeOk (w r : Nat) : Bool := let B := byeOf w r
  fromOk w r B.S true && fromOk w r B.D false && Nat.ble (headOf B.b) B.p && Nat.blt B.p B.b && Nat.blt B.b tlen && Nat.ble 24 B.p && Nat.blt (lpOf w r).K B.p && (infos.any fun y => Nat.beq y.1 B.p && Nat.beq y.2.1 0 && Nat.ble 1 y.2.2.1) && ((Instr.dsts (line B.p).2)[0]?).isSome &&
  (match line B.b with
    | (some (c, true), .bra u) => (look (bankAt B.b) c).any (fun t => sameT t (.binary (.setp (bif Nat.beq u B.X then .eq else .ne) 32 false) (.var (ans B.p 0)) (.lit 0))) && !Nat.beq u (B.b + 1) && (Nat.beq u B.X || Nat.beq B.X (B.b + 1))
    | _ => false) &&
  standLs.all fun q => !(roleAt q).testBit (2 * w + r) || [119, 146, 278, 3278, (lpOf w r).K].any (Nat.beq q) || within B.S q || within B.D q && taskLs.any (Nat.beq q)
/-- The warps with a loop over tasks. -/
def conL : List (Nat × Nat) := [4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15].flatMap fun w => [(w, 0), (w, 1)]
theorem byes_all : (conL.all fun (w, r) => byeOk w r) = true := by decide +kernel

variable {k : Job} {C : Calls} {W : World k C} {t u v : Thread k} {i j K n : Nat} {a : Access Loc Empty .thread}

/-- What is checked of all loops holds of a thread's. -/
theorem con_all {P : Nat → Nat → Bool} (h : (conL.all fun (w, r) => P w r) = true) (W : World k C) {t : Thread k} (hc : World.Con t) : P (wp t) (rk t) = true := by
  have hr := rk_lt t; have hw := W.wp_lt t
  refine List.all_eq_true.1 h (wp t, rk t) ?_
  unfold World.Con at hc
  have h1 := List.all_eq_true.1 (List.all_eq_true.1 (by decide +kernel : ((List.range 16).all fun w => (List.range 2).all fun r => Nat.blt w 4 || Nat.beq w 7 || conL.any fun x => Nat.beq x.1 w && Nat.beq x.2 r) = true) _ (List.mem_range.2 hw)) _ (List.mem_range.2 hr)
  simp only [Bool.or_eq_true, blt_dec, decide_eq_true_eq, Nat.beq_eq] at h1
  obtain ⟨⟨a, b⟩, h2, h3⟩ := List.any_eq_true.1 (h1.resolve_left (by omega))
  simp only [Bool.and_eq_true, Nat.beq_eq] at h3
  rwa [← h3.1, ← h3.2]

namespace World
/-- **Who is in such a region has come there by the branch.** -/
theorem from_branch (hc : Con v) {R : List (Nat × Nat)} {x : Bool} (ok : fromOk (wp v) (rk v) R x = true) : ∀ {i}, i < (W.runs v).length → W.Past v i → within R (W.pc v i) = true →
    ∃ j < i, W.pc v j = (byeOf (wp v) (rk v)).b ∧ (Nat.beq (W.pc v (j + 1)) (byeOf (wp v) (rk v)).X = x) ∧ ∀ m, j < m → m ≤ i → within R (W.pc v m) = true := by
  unfold fromOk at ok
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at ok
  obtain ⟨⟨ok, -⟩, -⟩ := ok
  intro i
  induction i with
  | zero =>
    intro _ _ h
    obtain ⟨⟨a, z⟩, h1, h2⟩ := List.any_eq_true.1 h
    simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h2
    have h3 := List.all_eq_true.1 ok _ h1
    simp only [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at h3
    have h4 := List.all_eq_true.1 h3.2 (W.pc v 0 - a) (List.mem_range.2 (by omega))
    rw [show a + (W.pc v 0 - a) = W.pc v 0 by omega, Bool.and_eq_true, decide_eq_true_eq] at h4
    have := (W.way v).pc0
    have h5 : W.pc v 0 = (env k v).entry := this
    rcases (W.set.text v).cases with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
  | succ i ih =>
    intro hi hp h
    obtain ⟨⟨a, z⟩, h1, h2⟩ := List.any_eq_true.1 h
    simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h2
    have h3 := List.all_eq_true.1 ok _ h1
    simp only [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at h3
    have h4 := List.all_eq_true.1 h3.2 (W.pc v (i + 1) - a) (List.mem_range.2 (by omega))
    rw [show a + (W.pc v (i + 1) - a) = W.pc v (i + 1) by omega, Bool.and_eq_true, decide_eq_true_eq] at h4
    have hl : W.pc v (i + 1) < tlen := by unfold tlen; omega
    have h5 := ((W.way v).came (i := i) (Nat.lt_of_succ_lt hi) hl (by change W.pc v (i + 1) ≠ 0; omega)).2
    have h6 := List.all_eq_true.1 h4.2 _ h5
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', ble_dec, blt_dec, decide_eq_true_eq, Nat.beq_eq, beq_iff_eq] at h6
    rcases h6 with ((⟨⟨h6, h65⟩, h7⟩ | h6) | h6) | ⟨h6, h7⟩
    · exact absurd ((role (Nat.lt_of_succ_lt hi) (hp.mono (Nat.le_succ i)) ⟨h6, h65⟩).symm.trans h7) (by decide)
    · exact absurd ((role hi hp ⟨h4.1, hl⟩).symm.trans h6) (by decide)
    · obtain ⟨j, h7, h8, h9, h10⟩ := ih (Nat.lt_of_succ_lt hi) (hp.mono (Nat.le_succ i)) h6
      exact ⟨j, by omega, h8, h9, fun m h11 h12 => by
        rcases Nat.lt_or_eq_of_le h12 with h13 | h13
        · exact h10 m h11 (by omega)
        · rw [h13]; exact h⟩
    · exact ⟨i, Nat.lt_succ_self i, h6, h7, fun m h8 h9 => by rw [show m = i + 1 by omega]; exact h⟩

/-- **The kind of a round's letter**, for a lane at the loop's branch: it goes behind the loop if and only if it is the end's. -/
theorem kind_at (hc : Con v) {j : Nat} (hj : j < (W.runs v).length) (hp : W.Past v j) (hpc : W.pc v j = (byeOf (wp v) (rk v)).b) :
    ∃ n y, rnd W v j = n + 1 ∧ W.Posted v.1 n 0 y ∧ (Nat.beq (W.pc v (j + 1)) (byeOf (wp v) (rk v)).X = true ↔ y = 0) := by
  have ok := con_all (P := byeOk) byes_all W hc
  unfold byeOk at ok
  generalize hB : byeOf (wp v) (rk v) = B at ok hpc ⊢
  simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, o3⟩, o4⟩, o5⟩, o6⟩, o7⟩, o8⟩, o9⟩, o10⟩, -⟩ := ok
  obtain ⟨⟨p, x, m, a⟩, i1, i2⟩ := List.any_eq_true.1 o8
  simp only [Bool.and_eq_true, Nat.beq_eq, ble_dec, decide_eq_true_eq] at i2
  obtain ⟨⟨rfl, rfl⟩, i3⟩ := i2
  obtain ⟨d0, hd0⟩ := Option.isSome_iff_exists.1 o9
  obtain ⟨a1, a2, a3, a4⟩ := ans_seen W hj hpc o3 o4
  obtain ⟨n, y, u, iu, k1, k2, k3⟩ := read_task i1 a1 (hp _ a2) (hp.mono a2.le) a3 (j := 0) i3 hd0 (by decide)
  have hy : W.ρ v j (ans B.p 0) = y := by rw [a4 0 (by decide), hd0, Option.bind_some, k2]; rfl
  have hr : rnd W v j = n + 1 := by
    rw [← k1]
    refine cnt_idle (K := (lp v).K) a2.le fun q q1 q2 hq => ?_
    obtain ⟨-, b3⟩ := (W.way v).stretch hj.le hpc (by unfold tlen at o5; unfold len; omega)
    have := b3 (j - q) (by omega)
    rw [show j - (j - q) = q by omega] at this
    change (W.st v q).pc = _ at hq
    unfold lp at hq
    omega
  refine ⟨n, y, hr, ⟨u, iu, k3⟩, ?_⟩
  have hy32 := told_lt k3
  split at o10
  swap
  · cases o10
  rename_i c t hl
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_dec, decide_eq_false_iff_not, Bool.or_eq_true, decide_eq_true_eq] at o10
  obtain ⟨⟨h1, h2⟩, h3⟩ := o10
  obtain ⟨tm, h4, h5⟩ := (Option.any_eq_true _ _).1 h1
  have h5 := sameT_eq h5
  have hb := took_br hj hpc hl h4
  rw [beq_dec, decide_eq_true_eq]
  by_cases hX : t = B.X
  · rw [decide_eq_true hX] at h5
    subst h5
    simp only [Bool.cond_true, Term.eval, op_eq, hy, Nat.mod_eq_of_lt hy32] at hb
    constructor
    · intro h; by_contra h0
      exact hb.1 (by rw [h, ← hX]; exact h2) (ite_eq_right (by simpa using h0))
    · intro h; by_contra h0
      have := hb.2 (by rw [← hX] at h0; exact h0)
      rw [ite_eq_left (by simp [h])] at this; cases this
  · rw [decide_eq_false hX] at h5
    subst h5
    have h3 := h3.resolve_left hX
    simp only [Bool.cond_false, Term.eval, op_ne, hy, Nat.mod_eq_of_lt hy32] at hb
    constructor
    · intro h; by_contra h0
      have := hb.2 (by rw [h]; exact Ne.symm hX)
      rw [ite_eq_left (by simpa using h0)] at this; cases this
    · intro h; by_contra h0
      exact hb.1 (by rw [← h3]; exact h0) (ite_eq_right (by rw [h]; decide))

/-- In the region no letter is waited for. -/
theorem same_round (hc : Con v) {R : List (Nat × Nat)} {x : Bool} (ok : fromOk (wp v) (rk v) R x = true) {j : Nat} (hj : W.pc v j = (byeOf (wp v) (rk v)).b) (h1 : j < i) (h : ∀ m, j < m → m ≤ i → within R (W.pc v m) = true) : rnd W v i = rnd W v j := by
  have ok2 := con_all (P := byeOk) byes_all W hc
  unfold byeOk at ok2
  unfold fromOk at ok
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at ok ok2
  refine cnt_idle h1.le fun q q1 q2 hq => ?_
  rcases Nat.lt_or_eq_of_le q1 with h7 | h7
  · have h8 := h q h7 q2.le
    rw [show W.pc v q = (lpOf (wp v) (rk v)).K from hq] at h8
    rw [ok.2] at h8; cases h8
  · subst h7
    have h7 := ok2.1.1.1.1.2
    have h8 := ok2.1.1.1.1.1.1.1.2
    rw [blt_dec, decide_eq_true_eq] at h7 h8
    have : (byeOf (wp v) (rk v)).b = (lpOf (wp v) (rk v)).K := hj.symm.trans hq
    omega

/-- **Who is behind its loop has heard the end**: at the branch, where its last round had just begun. -/
theorem heard_end (hc : Con v) (hi : i < (W.runs v).length) (hp : W.Past v i) (h : within (byeOf (wp v) (rk v)).S (W.pc v i) = true) :
    ∃ j n, j < i ∧ W.pc v j = (byeOf (wp v) (rk v)).b ∧ rnd W v j = n + 1 ∧ W.Posted v.1 n 0 0 ∧ rnd W v i = n + 1 := by
  have ok := con_all (P := byeOk) byes_all W hc
  unfold byeOk at ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨j, h1, h2, h3, h9⟩ := from_branch hc ok.1.1.1.1.1.1.1.1.1.1 hi hp h
  obtain ⟨n, y, h4, h5, h6⟩ := kind_at hc (h1.trans hi) (hp.mono h1.le) h2
  exact ⟨j, n, h1, h2, h4, h6.1 h3 ▸ h5, (same_round hc ok.1.1.1.1.1.1.1.1.1.1 h2 h1 h9).trans h4⟩
/-- **Who is in its loop has heard a task.** -/
theorem heard_task (hc : Con v) (hi : i < (W.runs v).length) (hp : W.Past v i) (h : within (byeOf (wp v) (rk v)).D (W.pc v i) = true) : ∃ n y, rnd W v i = n + 1 ∧ y ≠ 0 ∧ W.Posted v.1 n 0 y := by
  have ok := con_all (P := byeOk) byes_all W hc
  unfold byeOk at ok
  simp only [Bool.and_eq_true] at ok
  have o2 := ok.1.1.1.1.1.1.1.1.1.2
  obtain ⟨j, h1, h2, h3, h9⟩ := from_branch hc o2 hi hp h
  obtain ⟨n, y, h4, h5, h6⟩ := kind_at hc (h1.trans hi) (hp.mono h1.le) h2
  exact ⟨n, y, (same_round hc o2 h2 h1 h9).trans h4, fun h => absurd ((h6.2 h).symm.trans h3) (by decide), h5⟩

/-- **Where a thread that hears tasks stands for good**: at the wait for a letter, behind its loop, or at a task's wait in it. -/
theorem con_where (S : W.Stuck) (hc : Con v) (hs : W.Stands v i) :
    W.pc v i = (lp v).K ∧ W.Rests v i ∨ within (byeOf (wp v) (rk v)).S (W.pc v i) = true ∨ within (byeOf (wp v) (rk v)).D (W.pc v i) = true ∧ W.pc v i ∈ taskLs ∧ W.Rests v i := by
  have ok := con_all (P := byeOk) byes_all W hc
  unfold byeOk at ok
  simp only [Bool.and_eq_true] at ok
  have h1 := List.all_eq_true.1 ok.2 _ (stands_in hs)
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h1
  have h24 := stand_lt hs
  have rests : W.pc v i ≠ 6486 → W.Rests v i := fun h => hs.resolve_right fun h1 => h h1.2.2
  rcases h1 with ((h1 | h1) | h1) | ⟨h1, h2⟩
  · exact absurd ((role hs.lt hs.past h24).symm.trans h1) (by decide)
  · obtain ⟨p, h2, h3⟩ := List.any_eq_true.1 h1
    have h3 : W.pc v i = p := Nat.beq_eq.symm ▸ h3
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
    rcases h2 with h | h | h | h | h
    · exact (no_fore S (by simp [h3, h]) (rests (by omega))).elim
    · exact (no_fore S (by simp [h3, h]) (rests (by omega))).elim
    · exact (no_fore S (by simp [h3, h]) (rests (by omega))).elim
    · exact (no_first S (.inr (h3.trans h)) (rests (by omega))).elim
    · refine .inl ⟨h3.trans h, rests ?_⟩
      have : ∀ w < 16, ∀ r < 2, (lpOf w r).K ≠ 6486 := by decide
      rw [h3, h]; exact this _ (W.wp_lt v) _ (rk_lt v)
  · exact .inr (.inl h1)
  · have h2 : W.pc v i ∈ taskLs := by
      obtain ⟨p, h2, h3⟩ := List.any_eq_true.1 h2
      rwa [show W.pc v i = p from Nat.beq_eq.symm ▸ h3]
    exact .inr (.inr ⟨h1, h2, rests fun h => by rw [h] at h2; exact absurd h2 (by decide)⟩)
end World
end Lachesis.MegaMoeEightGpus
