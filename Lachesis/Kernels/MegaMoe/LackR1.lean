import Kernels.MegaMoe.TaskD
import Kernels.MegaMoe.LackJ3
import Kernels.MegaMoe.CountR

/-! # The end of a pair's tasks: whom its letter reaches, and when -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

/-- A warp's load of its letter's kind, the branch by which it leaves its loop for kind 0, and the first line behind it; then all lines behind it. -/
def exitOf (w r : Nat) : Nat × Nat × Nat × List (Nat × Nat) := bif Nat.beq w 4 then (1379, 1382, 5873, [(5873, 5924)]) else bif Nat.beq w 5 then (1688, 1691, 1917, [(1917, 1921), (5923, 5924)])
  else bif Nat.beq w 6 then (bif Nat.beq r 0 then (2068, 2070, 2331, [(2331, 2348), (5923, 5924)]) else (2446, 2448, 2344, [(2344, 2348), (5923, 5924)])) else (2920, 2923, 5395, [(5395, 5873), (5923, 5924)])
/-- Of a role: the way behind the branch is entered by it only, and never left. -/
def exitOk (w r : Nat) : Bool := let (p0, b, X, S) := exitOf w r
  (S.all fun (x, y) => (List.range (y - x)).all fun j => Nat.ble 24 (x + j) && (predR (2 * w + r) (x + j)).all fun p => within S p || Nat.beq p b && Nat.beq (x + j) X) &&
  (S.all fun (x, y) => (List.range (y - x)).all fun j => (Warp.succs (x + j) (line (x + j)).1 (line (x + j)).2).all fun q => within S q || Nat.beq q len || !((List.range len).contains q)) &&
  !within S b && !within S (lpOf w r).K && !within S (lpOf w r).A
/-- The warps with a loop over tasks. -/
def conL : List (Nat × Nat) := ((List.range 16).filter fun w => Nat.ble 4 w && !Nat.beq w 7).flatMap fun w => [(w, 0), (w, 1)]
theorem exits_ok : (conL.all fun (w, r) => exitOk w r) = true := by decide +kernel
/-- At line `p`, in the block of a loop's load of the kind, the kind is at hand. -/
def kindOk (w r p : Nat) : Bool := let (p0, b, X, S) := exitOf w r; let K := (lpOf w r).K
  Nat.ble (headOf p) p0 && Nat.blt p0 p && Nat.ble b p && Nat.blt p len && Nat.blt K p0 && (infos.any fun y => Nat.beq y.1 p0 && Nat.beq y.2.1 0 && Nat.ble 1 y.2.2.1) && ((Instr.dsts (line p0).2)[0]?).isSome &&
  (match line b with | (some (c, true), .bra u) => Nat.beq u X && !Nat.beq X (b + 1) && (look (bankAt b) c).any fun t => sameT t (.binary (.setp .eq 32 false) (.var (ans p0 0)) (.lit 0)) | _ => false)
def kinds3 (w r : Nat) : Bool := kindOk w r (exitOf w r).2.1 && kindOk w r (lpOf w r).A && (!Nat.ble 8 w || kindOk w r 2940)
theorem kinds_ok8 : (conL.all fun (w, r) => kinds3 w r) = true := by decide +kernel

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat}

/-- What is checked of all loops holds of a thread's. -/
theorem con_all {P : Nat → Nat → Bool} (h : (conL.all fun (w, r) => P w r) = true) (W : World k d C) {t : Thread k} (hc : World.Con t) : P (wp t) (rk t) = true := by
  refine List.all_eq_true.1 h (wp t, rk t) ?_
  have h1 := W.wp_lt t; have h2 := rk_lt t
  obtain ⟨h3, h4⟩ := hc
  simp only [conL, List.mem_flatMap, List.mem_filter, List.mem_range, Bool.and_eq_true, ble_dec, decide_eq_true_eq, Bool.not_eq_true', beq_dec, decide_eq_false_iff_not, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
  exact ⟨wp t, ⟨h1, h3, h4⟩, by omega⟩

namespace World
/-- A thread's line before, by its role. -/
theorem from_role {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t (i + 1)) (hl : W.pc t (i + 1) < len) : W.pc t i ∈ predR (2 * wp t + rk t) (W.pc t (i + 1)) := by
  have T := W.way t
  have hl' := T.pc_lt hi
  obtain ⟨h0, hm⟩ := T.came hi hl
  refine List.mem_filter.2 ⟨hm, ?_⟩
  rw [Bool.or_eq_true, blt_dec, decide_eq_true_eq]
  by_cases h24 : W.pc t i < 24
  · exact .inl h24
  · right
    have hf := fit (W := W) (t := t) (i := i) hi.le (hp.mono (Nat.le_succ i)) (by omega)
    rw [Bool.and_eq_true]
    refine ⟨hf.2 hl', ?_⟩
    have hr2 : rk t < 2 := Nat.mod_lt _ (by decide)
    exact T.may_go hi (by rw [hf.1.base 0 rfl]; change rk t = _; omega) (by rw [hf.1.base 284 rfl]; change wp t = _; omega)

/-- The lines behind a thread's loop over tasks. -/
abbrev exitS (t : Thread k) : List (Nat × Nat) := (exitOf (wp t) (rk t)).2.2.2
abbrev exitB (t : Thread k) : Nat := (exitOf (wp t) (rk t)).2.1
abbrev exitX (t : Thread k) : Nat := (exitOf (wp t) (rk t)).2.2.1

theorem exit_facts (W : World k d C) {t : Thread k} (hc : Con t) : (∀ q, within (exitS t) q = true → 24 ≤ q ∧ ∀ p ∈ predR (2 * wp t + rk t) q, within (exitS t) p = true ∨ p = exitB t ∧ q = exitX t) ∧
    (∀ p, within (exitS t) p = true → ∀ q ∈ Warp.succs p (line p).1 (line p).2, q < len → within (exitS t) q = true) ∧ within (exitS t) (exitB t) = false ∧ within (exitS t) (lp t).K = false ∧ within (exitS t) (lp t).A = false := by
  have h := con_all (P := exitOk) exits_ok W hc
  unfold exitOk at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have at_ : ∀ q, within (exitS t) q = true → ∃ x y, (x, y) ∈ exitS t ∧ x ≤ q ∧ q < y := fun q hq => by
    obtain ⟨⟨x, y⟩, h6, h7⟩ := List.any_eq_true.1 hq
    simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h7
    exact ⟨x, y, h6, h7⟩
  refine ⟨fun q hq => ?_, fun p hp q hq hl => ?_, h3, h4, h5⟩
  · obtain ⟨x, y, h6, h7, h8⟩ := at_ q hq
    have h9 := List.all_eq_true.1 (List.all_eq_true.1 h1 _ h6) (q - x) (List.mem_range.2 (by omega))
    rw [show x + (q - x) = q by omega, Bool.and_eq_true, ble_dec, decide_eq_true_eq] at h9
    refine ⟨h9.1, fun p hp => ?_⟩
    have := List.all_eq_true.1 h9.2 p hp
    rw [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at this
    exact this
  · obtain ⟨x, y, h6, h7, h8⟩ := at_ p hp
    have h9 := List.all_eq_true.1 (List.all_eq_true.1 h2 _ h6) (p - x) (List.mem_range.2 (by omega))
    rw [show x + (p - x) = p by omega] at h9
    have := List.all_eq_true.1 h9 q hq
    rw [Bool.or_eq_true, Bool.or_eq_true, Nat.beq_eq] at this
    rcases this with (h | h) | h
    · exact h
    · omega
    · have h0 : (List.range len).contains q = true := by simpa using hl
      rw [h0] at h; cases h

/-- **Who is behind its loop has left it by the branch.** -/
theorem exit_back {t : Thread k} (hc : Con t) : ∀ {i}, i ≤ (W.runs t).length → W.Past t i → within (exitS t) (W.pc t i) = true → ∃ j < i, W.pc t j = exitB t ∧ W.pc t (j + 1) = exitX t ∧ ∀ m, j < m → m ≤ i → within (exitS t) (W.pc t m) = true := by
  obtain ⟨f1, -, -⟩ := exit_facts W hc
  intro i
  induction i with
  | zero => intro _ _ h; have := (f1 _ h).1; rw [show W.pc t 0 = 0 from (W.way t).pc0] at this; omega
  | succ i ih =>
    intro hi hp h
    have hl : W.pc t (i + 1) < len := by
      obtain ⟨⟨x, y⟩, h6, h7⟩ := List.any_eq_true.1 h
      simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h7
      have := con_all (P := fun w r => (exitOf w r).2.2.2.all fun x => Nat.ble x.2 len) (by decide) W hc
      have := List.all_eq_true.1 this _ h6
      rw [ble_dec, decide_eq_true_eq] at this; exact lt_of_lt_of_le h7.2 this
    rcases (f1 _ h).2 _ (from_role hi hp hl) with h1 | ⟨h1, h2⟩
    · obtain ⟨j, h3, h4, h5, h6⟩ := ih (Nat.le_of_succ_le hi) (hp.mono (Nat.le_succ i)) h1
      exact ⟨j, by omega, h4, h5, fun m h7 h8 => by
        rcases Nat.lt_or_eq_of_le h8 with h9 | h9
        · exact h6 m h7 (by omega)
        · rw [h9]; exact h⟩
    · exact ⟨i, Nat.lt_succ_self i, h1, h2, fun m h7 h8 => by rw [show m = i + 1 by omega]; exact h⟩

/-- **The kind of a round's letter**, for a lane that is at the loop's branch or behind it in the same block. -/
theorem kind_at {t : Thread k} (hc : Con t) {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hk : kindOk (wp t) (rk t) (W.pc t i) = true) :
    ∃ n y, rnd W t i = n + 1 ∧ Posted W t.1 n 0 y ∧ (exitB t < W.pc t i → y ≠ 0) ∧ (W.pc t i = exitB t → (W.pc t (i + 1) = exitX t → y = 0) ∧ (W.pc t (i + 1) ≠ exitX t → y ≠ 0)) := by
  have T := W.way t
  unfold kindOk at hk
  simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at hk
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := hk
  generalize hp0 : (exitOf (wp t) (rk t)).1 = p0 at *
  obtain ⟨m1, q1, b1, b2⟩ := infos_get h6
  obtain ⟨d0, hd0⟩ := Option.isSome_iff_exists.1 h7
  obtain ⟨c1, c2, c3, c4⟩ := ans_seen W hi rfl h1 h2
  obtain ⟨n, y, u, iu, f1, f2, f3⟩ := read_task b1 c1 (hp _ c2) (hp.mono c2.le) c3 b2 hd0 (by decide)
  have hrnd : rnd W t i = rnd W t (i - (W.pc t i - p0)) := cnt_same (by omega) fun m g1 g2 => by
    obtain ⟨-, k2⟩ := T.stretch hi.le rfl h4
    have k3 := k2 (i - m) (by show i - m ≤ W.pc t i - headOf (W.pc t i); omega)
    rw [show i - (i - m) = m by omega] at k3
    rw [k3]; change W.pc t i - (i - m) ≠ _; unfold lp; omega
  have hpb : p0 < exitB t := by
    have h := con_all (P := fun w r => Nat.blt (exitOf w r).1 (exitOf w r).2.1) (by decide) W hc
    rw [blt_dec, decide_eq_true_eq] at h; rw [← hp0]; exact h
  have v0 : W.ρ t i (ans p0 0) = y := by rw [c4 0 (by decide), hd0, Option.bind_some, f2]; rfl
  have hy : y < 2 ^ 32 := by
    obtain ⟨-, -, -, -, -, -, ⟨-, tm, -, h⟩ | ⟨-, h⟩⟩ := f3 <;> rw [h] <;> [exact Nat.mod_lt _ (by decide); decide]
  split at h8
  swap
  · cases h8
  rename_i c u0 hb
  simp only [Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true', beq_dec, decide_eq_false_iff_not] at h8
  obtain ⟨⟨h0, hne⟩, h8⟩ := h8
  obtain rfl := of_decide_eq_true h0
  obtain ⟨tq, h9, h10⟩ := (Option.any_eq_true _ _).1 h8
  have h10 := sameT_eq h10; subst h10
  refine ⟨n, y, by omega, ⟨u, iu, f3⟩, fun h => ?_, fun h => ⟨fun h' => ?_, fun h' => ?_⟩⟩
  · have := T.passed1 (q := exitB t) hi.le rfl h4 (h1.trans hpb.le) h hb h9 (by
      simp only [Term.avoids, Bool.and_true, Bool.or_eq_true, blt_dec, ble_dec, decide_eq_true_eq]; left; unfold ans; omega)
    simp only [Term.eval, op_eq] at this
    rw [show W.ρ t i (ans p0 0) = y from v0] at this
    rintro rfl; simp at this
  · have := (took_br hi h hb h9).1 (by rw [h']; exact hne)
    simp only [Term.eval, op_eq] at this
    rw [show W.ρ t i (ans p0 0) = y from v0] at this
    by_contra h0
    rw [ite_eq_right (by rw [Nat.mod_eq_of_lt hy]; simpa using h0)] at this; exact this rfl
  · have := (took_br hi h hb h9).2 h'
    simp only [Term.eval, op_eq] at this
    rw [show W.ρ t i (ans p0 0) = y from v0] at this
    rintro rfl; simp at this

/-- **The letters of the rounds that a lane is through are tasks.** -/
theorem heard_task {t : Thread k} (hc : Con t) {i r : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (hr : r < cnt (W.st t) (lp t).A i) : ∃ y, y ≠ 0 ∧ Posted W t.1 r 0 y := by
  obtain ⟨j, h1, h2, h3⟩ := (W.way t).nth hr
  have hjl : j < (W.runs t).length := by omega
  have hk := con_all (P := kinds3) kinds_ok8 W hc
  simp only [kinds3, Bool.and_eq_true] at hk
  have h2 : W.pc t j = (lp t).A := h2
  obtain ⟨n, y, k1, k2, k3, -⟩ := kind_at hc hjl (hp.mono h1.le) (by rw [h2]; exact hk.1.2)
  have h4 : n = r := by
    have e1 := (W.way t).pot (lp1 t).hK hjl.le ((W.way t).pc_lt hjl) (by rw [show (W.st t j).pc = (lp t).A from h2]; exact (lp2 t).pA.2.2.2.1)
    have e2 := (W.way t).pot (lp2 t).hA hjl.le ((W.way t).pc_lt hjl) (by rw [show (W.st t j).pc = (lp t).A from h2]; exact (lp2 t).pA.2.2.2.2)
    simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at e1 e2
    unfold rnd at k1; omega
  subst h4
  refine ⟨y, k3 ?_, k2⟩
  rw [h2]
  have := con_all (P := fun w r => Nat.blt (exitOf w r).2.1 (lpOf w r).A) (by decide) W hc
  rw [blt_dec, decide_eq_true_eq] at this; exact this

/-- **Who is behind its loop has heard the end**: in its last round; where it left, `j`, the round had just begun. -/
theorem heard_end {t : Thread k} (hc : Con t) {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (h : within (exitS t) (W.pc t i) = true) : ∃ n j, rnd W t i = n + 1 ∧ Posted W t.1 n 0 0 ∧ j < i ∧ W.pc t j = exitB t ∧ rnd W t j = n + 1 ∧ cnt (W.st t) (lp t).A i = cnt (W.st t) (lp t).A j := by
  obtain ⟨j, h1, h2, h3, h4⟩ := exit_back hc hi hp h
  have hk := con_all (P := kinds3) kinds_ok8 W hc
  simp only [kinds3, Bool.and_eq_true] at hk
  obtain ⟨n, y, k1, k2, -, k4⟩ := kind_at hc (i := j) (by omega) (hp.mono h1.le) (by rw [h2]; exact hk.1.1)
  obtain rfl := (k4 h2).1 h3
  obtain ⟨-, -, f3, f4, f5⟩ := exit_facts W hc
  have ne : ∀ {K : Nat}, within (exitS t) K = false → exitB t ≠ K → cnt (W.st t) K i = cnt (W.st t) K j := fun {K} h5 h6 => cnt_same h1.le fun m g1 g2 h7 => by
    rcases Nat.lt_or_eq_of_le g1 with h8 | h8
    · have := h4 m h8 g2.le; rw [show W.pc t m = K from h7, h5] at this; cases this
    · subst h8; exact h6 (h2.symm.trans h7)
  have hd := con_all (P := fun w r => !Nat.beq (exitOf w r).2.1 (lpOf w r).K && !Nat.beq (exitOf w r).2.1 (lpOf w r).A) (by decide) W hc
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_dec, decide_eq_false_iff_not] at hd
  exact ⟨n, j, (ne f4 hd.1).trans k1, k2, h1, h2, k1, ne f5 hd.2⟩

/-- **A lane of the scheduler goes on to the loop's next round if the round's letter is a task, and leaves if it is the end.** -/
theorem sched_ways (TN : Lanes W N) {v : Thread k} (hs : Sched v) {J r c y : Nat} (hJ : J < (W.runs v).length) (hp : W.Past v (J + 1)) (hpc : W.pc v J = 2678) (hr : cnt (W.st v) 1270 J = r + 1) (hc : ld c = ld v.1) (hy : Posted W c r 0 y) : (y ≠ 0 → W.pc v (J + 1) ≠ 2700) ∧ (y = 0 → W.pc v (J + 1) = 2700) := by
  obtain ⟨-, -, -, -, -, -, -, -, h9, h10⟩ := heads_loop
  have hld : ∀ {u : Thread k}, Sched u → ld u.1 = u.1.val := fun h => by have := h.2; unfold rk at this; unfold ld; omega
  constructor
  · intro h0 h27
    obtain ⟨u, iu, J', s, g, T, hT, -, k0, k1, k2, k3, k4, -⟩ := job_won TN hy h0
    have hsu : Sched u := ⟨hT.2.2.2.2.1, by have := hT.2.2.2.1; unfold rk; unfold ld at this; omega⟩
    have hm : Mate u v := ⟨Fin.ext (by rw [hT.2.2.2.1, hc, hld hs]), hsu.1.trans hs.1.symm⟩
    obtain ⟨g', hW⟩ := mates_won TN hm k4 (k0.trans hT.1.le) k2 k1 hJ.le (hp.mono (Nat.le_succ J)) hpc (k3.trans hr.symm)
    have := (took_br hJ hpc h9 h10).1 (by rw [h27]; decide)
    exact this hW.2.2.2.2.1
  · rintro rfl
    obtain ⟨u, iu, hT⟩ := hy
    have hsu : Sched u := ⟨hT.2.2.2.2.1, by have := hT.2.2.2.1; unfold rk; unfold ld at this; omega⟩
    have hm : Mate v u := ⟨Fin.ext (by rw [hT.2.2.2.1, hc, hld hs]), hs.1.trans hsu.1.symm⟩
    -- the lane that told the end had left
    have h11 : W.pc u iu = 2711 := by
      rcases stand TN hT with ⟨h, -⟩ | ⟨-, J', s, g, T, -, -, -, -, h, tm, h5, h6⟩
      · exact h
      · exfalso
        obtain rfl : tm = .var 138404 := (Option.some.inj h5).symm
        have := h.2.2.2.1
        simp only [Term.eval, this] at h6
        rcases kd_cases s with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] at h6 <;> cases h6
    obtain ⟨-, -, -, -, l1, l2⟩ := line2692
    obtain ⟨m, m1, m2, m3, m4, m5, -⟩ := arrived W hT.1.le hT.2.1 h11 (by decide) l1 (by decide) (by decide) (by decide)
    have m6 := came_from W m2 m4 (by decide) (by decide +kernel)
    rw [l2, List.mem_singleton] at m6
    have hne := (took_br m2 m6 h9 h10).1 (by rw [m4]; decide)
    have hcu : cnt (W.st u) 1270 m = r + 1 := by rw [← hT.2.2.2.2.2.1, ← m5, cnt_step m6 (by decide)]
    obtain ⟨j, rfl⟩ : ∃ j, J = j + 1 := by
      cases J with
      | zero => exact absurd ((W.way v).pc0.symm.trans hpc) (by decide)
      | succ j => exact ⟨j, rfl⟩
    have hq : W.pc v (j + 1 + 1) = 2700 := by
      by_contra hq
      have h0 := (took_br hJ hpc h9 h10).2 hq
      rcases out TN (show j < (W.runs v).length by omega) (hp.mono (Nat.le_succ _)) hpc with ⟨s, g, T, hW, -⟩ | ⟨hL, -⟩
      · obtain ⟨g', hW'⟩ := mates_won TN hm hW hJ.le (hp.mono (Nat.le_succ _)) hpc (by omega) (m3.mono (Nat.le_succ m)) m6 (hr.trans hcu.symm)
        exact hne hW'.2.2.2.2.1
      · simp only [Term.eval] at h0; rw [hL.2.1] at h0; cases h0
    exact hq
end World
end Lachesis.MegaMoe
