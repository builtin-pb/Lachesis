import Kernels.MegaMoeEightGpus.Jobs10

/-!
# A turn ended was told to both blocks

Before a turn ends the warp meets, so the two lanes that tell have told: the lanes 0 and 1, each to its block. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Arith Look

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-- Of a loop: the line that tells, the jump past the telling, the last line of the telling, the warp's meeting behind it. -/
def ends_ : List (Nat × Nat × Nat × Nat × Nat) := [(0, 1199, 1186, 1203, 1204), (1, 3107, 3095, 3109, 3110), (2, 3203, 3190, 3207, 3208)]
theorem ends_text : ∀ x ∈ ends_, headOf (turnEnd x.1) = x.2.2.2.2 ∧ predT x.2.2.2.2 = [x.2.2.1, x.2.2.2.1] ∧ (cutOf x.2.2.2.2).isSome = true ∧ headOf x.2.2.2.1 ≤ x.2.1 ∧ x.2.1 < x.2.2.2.1 ∧ x.2.2.2.1 < tlen ∧ x.2.2.2.2 < turnEnd x.1 ∧ turnEnd x.1 < tlen ∧
    brOk x.2.2.1 x.2.2.2.2 (.binary (.setp .gt 32 false) (.unary .mov (.var 2)) (.lit 1)) = true ∧ x.2.2.2.2 ≠ x.2.2.1 + 1 ∧ (line x.2.2.2.2).2.mask.isSome = true ∧ (∃ T ∈ taskT8, T.1 = x.2.1) ∧ x.2.1 < x.2.2.2.2 := by decide +kernel
theorem ends_meet : ∀ x ∈ ends_, line x.2.2.2.2 = (none, .barWarp (.imm 4294967295)) := by decide +kernel
theorem ends_calm : ∀ x ∈ ends_, ∀ e ∈ [1210, 2714, 3117, 3214], ((List.range (x.2.2.2.1 + 1 - x.2.1)).all fun j => !Nat.beq (x.2.1 + j) e) = true ∧ ((List.range (turnEnd x.1 - x.2.2.2.2)).all fun j => !Nat.beq (x.2.2.2.2 + j) e) = true := by decide
theorem ends_same : together 1210 = true ∧ together 2714 = true ∧ together 3117 = true ∧ together 3214 = true := by decide +kernel

namespace World
/-- A lane's meetings only grow. -/
theorem meets_up {t : Thread k} {i : Nat} : ∀ {j}, i ≤ j → j ≤ (W.runs t).length → W.Past t j → (W.st t i).meets ≤ (W.st t j).meets := fun {j} => by
  induction j with
  | zero => intro h _ _; rw [show i = 0 by omega]
  | succ j ih =>
    intro h hj hp
    rcases Nat.lt_or_eq_of_le h with h1 | h1
    · have h2 := ih (by omega) (by omega) (hp.mono (Nat.le_succ j))
      by_cases hm : (line (W.pc t j)).2.mask.isSome
      · have := meets_next (show j < _ by omega) hp hm; omega
      · have := (W.nx (List.getElem?_eq_getElem hj)).meets0 (by simpa using hm); omega
    · rw [h1]
/-- **At a warp's barrier that has returned each lane has been.** -/
theorem mate_there {t : Thread k} {r l : Nat} (hr : r < (W.runs t).length) (hp : W.Past t (r + 1)) {m : Src Nat} (hln : line (W.pc t r) = (none, .barWarp m)) (hl : l < 32) :
    ∃ (u : Thread k) (i : Nat), u.1 = t.1 ∧ wp u = wp t ∧ ln u = l ∧ i < (W.runs u).length ∧ W.Past u i ∧ (W.st u i).meets = (W.st t r).meets ∧ W.pc u i = W.pc t r := by
  have hrr := List.getElem?_eq_getElem hr
  have hd : W.Done t r := hp r (Nat.lt_succ_self r)
  have hf := W.all_good hrr (by rw [hln]; rfl) hd (hp.mono (Nat.le_succ r))
  obtain ⟨told, pick, hs⟩ := (W.nx hrr).took hln hf
  simp only [Instr.step] at hs
  replace hs := bind_iff.1 hs; obtain ⟨_, -, hs⟩ := hs
  replace hs := bind_iff.1 hs; obtain ⟨_, -, hs⟩ := hs
  obtain ⟨u0, h1, h2, h3⟩ := meet_gives hs hf
  obtain ⟨sm, v, hwt⟩ := meet_wait hs hf
  rw [(W.nx hrr).whole hln rfl] at hwt
  obtain ⟨f, hq⟩ := heard_all hrr hd ⟨1, sm, v, hwt⟩ h3 ⟨l, hl⟩
  have hsite := meet_site hs hf hq
  obtain ⟨u, i', r', g1, g2, g3, g4, g5, g6, g7, -⟩ := offer_of hrr hd ⟨1, sm, v, hwt⟩ h3 hq
  exact ⟨u, i', g1, g2, g3, (List.getElem?_eq_some_iff.1 g4).1, g5, g6, g7.trans hsite⟩
/-- The turn at a telling is counted by its loop's last lines, for both. -/
theorem tn_counts {t u : Thread k} {i j : Nat} (h : ∀ e ∈ [1210, 2714, 3117, 3214], cnt (W.st t) e i = cnt (W.st u) e j) : W.tn t i = W.tn u j := by
  have h1 : W.tn t i = _ := turns_eq (st := W.st t) (i := i) (show schedTurns.Nodup by decide)
  have h2 : W.tn u j = _ := turns_eq (st := W.st u) (i := j) (show schedTurns.Nodup by decide)
  rw [h1, h2]
  simp only [schedTurns, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [h 1210 (by simp), h 2714 (by simp), h 3117 (by simp), h 3214 (by simp)]

/-- **At the end of a turn both telling lanes have told it.** -/
theorem both_told {x : Nat × Nat × Nat × Nat × Nat} (hx : x ∈ ends_) {t : Thread k} {j : Nat} (hj : j < (W.runs t).length) (hp : W.Past t (j + 1)) (hpc : W.pc t j = turnEnd x.1) {l : Nat} (hl : l < 2) :
    ∃ (u : Thread k) (iu : Nat), Mate u t ∧ ln u = l ∧ iu < (W.runs u).length ∧ W.Past u iu ∧ W.pc u iu = x.2.1 ∧ (W.st u iu).meets ≤ (W.st t j).meets ∧ ∀ e ∈ [1210, 2714, 3117, 3214], cnt (W.st u) e iu = cnt (W.st t) e j := by
  obtain ⟨m, p, b, q, H⟩ := x
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, -, a12⟩ := ends_text _ hx
  have calm := ends_calm _ hx
  simp only at a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 hpc calm ⊢
  -- back at the warp's meeting
  obtain ⟨g1, g2, g3, -⟩ := to_head W hj.le hpc (by unfold len; unfold tlen at a8; omega)
  rw [a1] at g1 g2 g3
  have hr : j - (turnEnd m - H) < j := by omega
  have c1 : ∀ e ∈ [1210, 2714, 3117, 3214], cnt (W.st t) e (j - (turnEnd m - H)) = cnt (W.st t) e j := fun e he => (Look.cnt_same (by omega) fun y b1 b2 b3 => by
    have h1 := List.all_eq_true.1 (calm e he).2 (y - (j - (turnEnd m - H))) (List.mem_range.2 (by omega))
    have h2 := g3 y b1 (by omega)
    rw [← h2, show W.pc t y = e from b3] at h1; simp at h1).symm
  have hle : (W.st t (j - (turnEnd m - H))).meets ≤ (W.st t j).meets := meets_up (by omega) hj.le (hp.mono (Nat.le_succ j))
  generalize j - (turnEnd m - H) = r at *
  have hrl : r < (W.runs t).length := by omega
  have hpr := hp.mono (show r + 1 ≤ j + 1 by omega)
  have hm : (line (W.pc t r)).2.mask.isSome := by rw [g2]; exact a11
  -- the lane has been there too
  obtain ⟨u, i', b1, b2, b3, b4, b5, b6, b7⟩ := mate_there hrl hpr (by rw [g2]; exact ends_meet _ hx) (show l < 32 by omega)
  have hmt : Mate u t := ⟨b1, b2⟩
  obtain ⟨⟨hT, -⟩, -⟩ := (prem W).meet ⟨b1.symm, b2.symm⟩ hrl b4 (hpr.mono (Nat.le_succ r)) b5 (W.clean (hpr.mono (Nat.le_succ r))) (W.clean b5) hm (by rw [b7]; exact hm) trivial b6.symm
  have hu : W.pc u i' = H := b7.trans g2
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (not_first W (t := u) (i := i') (by rw [hu]; omega))
  have hn : n < (W.runs u).length := by have : n + 1 < _ := b4; omega
  have hpr2 := came_from W hn hu (by omega) (by omega) a3
  rw [a2] at hpr2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr2
  have hq : W.pc u n = q := hpr2.resolve_left fun h => by
    obtain ⟨r', l1, l2⟩ := brOk_is a9
    have h1 := (took_br hn h l1 l2).1 (by rw [show W.pc u (n + 1) = H from hu]; exact a10)
    have h2 : W.ρ u n 2 = ln u := ln_num hn.le
    simp only [Term.eval, op_mov, op_gt, h2] at h1
    have := ite10 h1; omega
  obtain ⟨f1, f2, f3, -⟩ := to_head W hn.le hq (by unfold len; unfold tlen at a6; omega)
  have fp : ∀ y, n - (q - p) ≤ y → y ≤ n → W.pc u y = p + (y - (n - (q - p))) := fun y c1 c2 => by rw [f3 y (by omega) c2]; omega
  refine ⟨u, n - (q - p), hmt, b3, by omega, b5.mono (by omega), by rw [fp _ le_rfl (by omega)]; omega, ?_, fun e he => ?_⟩
  · have h1 : (W.st u (n - (q - p))).meets ≤ (W.st u (n + 1)).meets := meets_up (by omega) b4.le b5
    have h2 : (W.st u (n + 1)).meets = (W.st t r).meets := b6
    omega
  · have h1 : cnt (W.st u) e (n + 1) = cnt (W.st u) e (n - (q - p)) := Look.cnt_same (by omega) fun y b1 b2 b3 => by
      have h1 := List.all_eq_true.1 (calm e he).1 (y - (n - (q - p))) (List.mem_range.2 (by omega))
      rw [← fp y b1 (by omega), show W.pc u y = e from b3] at h1; simp at h1
    have h2 := hT.cnt e (by simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> [exact ends_same.1; exact ends_same.2.1; exact ends_same.2.2.1; exact ends_same.2.2.2])
    rw [← h1, ← c1 e he]; exact h2.symm
end World
end Lachesis.MegaMoeEightGpus
