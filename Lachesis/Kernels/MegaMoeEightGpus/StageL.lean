import Kernels.MegaMoeEightGpus.StageK

/-! # The accumulators' updates -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Exec.Ring2

set_option maxRecDepth 100000

theorem acE : ∀ q < tlen, potOk (tab [(0, 286, 0), (1088, 1095, 0), (1102, 1107, 0), (3249, 3256, 0), (3257, 3437, 0), (3437, 3459, 1), (3459, 5767, 0), (6492, 6502, 0)]) [(3436, 1), (3458, -1)] q = true := tab_ok (by decide +kernel)
theorem mmB : ∀ q < tlen, potOk (tab [(0, 286, 0), (1088, 1090, 0), (1102, 1104, 0), (1952, 1954, 0), (1959, 2100, 0), (2100, 2139, 1), (2139, 2377, 0), (2377, 2390, 1)]) [(2099, 1), (2138, -1)] q = true := tab_ok (by decide +kernel)
/-- Each lane of the epilogue gives an accumulator back once a round. -/
theorem onceE : onceOk 3436 backL [(3428, 3437), (4912, 5189), (5686, 5767), (6496, 6497), (6501, 6502)] = true := by decide +kernel
theorem backs_ok : (backL.all fun p => freeL.any (fun y => Nat.beq y.1 p) && match line p with
    | (none, .arrive sem sp _ (.disp _ 32 0) (.imm 1) tx) => decide (sem = .strong (.relaxed, .relaxed) .cluster) && decide (sp = .cluster) && isAt p tx [] fun _ _ _ _ => 0
    | _ => false) = true := by decide +kernel
theorem same_x : (backL.all fun p => freeL.all fun y => !Nat.beq y.1 p || match line p with | (none, .arrive _ _ _ (.disp x 32 0) _ _) => Nat.beq x y.2.2.2 | _ => false) = true := by decide +kernel

variable {k : Job} {C : Calls} {W : World k C}
namespace World

/-- **A lane of the epilogue gives the round's accumulator back**, to the pair's first block. -/
theorem back_rec {t : Thread k} {i : Nat} (hx : W.pc t i ∈ backL) (hi : i < (W.runs t).length) (hp : W.Past t i) {rc : Rec} (hr : (W.runs t)[i]? = some rc) (hv : Valid (env k t) (W.st t i) rc (W.st t (i + 1))) :
    8 ≤ wp t ∧ ∃ n u, rnd W t i = n + 1 ∧ rc = ⟨[[.acc ⟨mb k (ld t.1) (229584 + 8 * (n % 2)), .rmw (.strong (.relaxed, .relaxed) .cluster) (.mb 1 0) (some .ret) u⟩]], []⟩ := by
  have hL : (W.pc t i, 144545, epL) ∈ accLp := List.mem_append_right _ (List.mem_map.2 ⟨_, hx, rfl⟩)
  obtain ⟨h24, -, -, -, h8, -⟩ := acc_role hL hi hp rfl
  obtain ⟨n, h1, h2⟩ := acc_count hL hi hp rfl
  refine ⟨h8 rfl, n, ?_⟩
  have h := List.all_eq_true.1 backs_ok _ hx
  have h' := List.all_eq_true.1 same_x _ hx
  rw [Bool.and_eq_true] at h
  obtain ⟨h3, h4⟩ := h
  obtain ⟨⟨p, a, b, x⟩, h5, h6⟩ := List.any_eq_true.1 h3
  rw [Nat.beq_eq] at h6
  have h' := List.all_eq_true.1 h' _ h5
  simp only at h6
  split at h4
  swap
  · cases h4
  rename_i sem sp z x' tx hl
  simp only [hl, h6, Nat.beq_refl, Bool.not_true, Bool.false_or, Nat.beq_eq] at h'
  subst h'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h4
  obtain ⟨⟨rfl, rfl⟩, h7⟩ := h4
  have h8 : (W.st t i).val (env k t) (.disp x' 32 0) = some (1024 + 229584 + 8 * (W.ρ t i 144545 % 2)) := by first | exact free_addr hi hp h6.symm h5 | exact free_at hi hp h6.symm h5
  obtain ⟨v, l, vn, c, vt, u, g1, g2, g3, g4, g5, g6⟩ := (W.nx hr).rec_arrive hl hv
  rw [h8] at g1; cases g1
  have h9 := val hi hp rfl h24 _ _ h7 (fun _ => rfl)
  rw [g5] at h9; cases h9
  have hld : ld t.1 % 2 = 0 := by unfold ld; omega
  have := mb_both W.set t (c := ld t.1) (by unfold ld; omega) (o := 229584 + 8 * (n % 2)) (by unfold smBytes; omega) (by omega)
  rw [hld] at this
  rw [show 1024 + 229584 + 8 * (W.ρ t i 144545 % 2) = sa 0 (229584 + 8 * (n % 2)) by unfold sa; omega, this] at g2
  cases g2; cases g3
  have hc : c.1 = 1 := by have : mbCount (1 % 2 ^ 32) = some ⟨1, by decide⟩ := rfl; rw [this] at g4; cases g4; rfl
  exact ⟨u, h1, by rw [g6, hc]; rfl⟩

/-- **The tokens' loader arrives at the round's accumulator**, of its own block. -/
theorem done_rec {t : Thread k} {i : Nat} (hpc : W.pc t i = 1442) (hi : i < (W.runs t).length) (hp : W.Past t i) {rc : Rec} (hr : (W.runs t)[i]? = some rc) (hv : Valid (env k t) (W.st t i) rc (W.st t (i + 1))) :
    wp t = 4 ∧ ∃ n u, rnd W t i = n + 1 ∧ rc = ⟨[[.acc ⟨mb k t.1 (229568 + 8 * (n % 2)), .rmw (.strong (.relaxed, .release) .cta) (.mb 1 0) (some .ret) u⟩]], []⟩ := by
  have hL : (1442, 117153, laL) ∈ accLp := by simp [accLp]
  obtain ⟨-, -, -, -, -, -, h4⟩ := acc_role hL hi hp hpc
  obtain ⟨n, h1, h2⟩ := acc_count hL hi hp hpc
  refine ⟨h4 rfl, n, ?_⟩
  obtain ⟨a, h5, h6⟩ := acc_place (p := 1442) (neg := false) (b := 229568) (v := 117153) (by decide) hi hp hpc
  obtain ⟨v, l, vn, c, vt, u, g1, g2, g3, g4, g5, g6⟩ := (W.nx hr).rec_arrive ((congrArg line hpc).trans (show line 1442 = (none, .arrive (.strong (.relaxed, .release) .cta) (.sp .shared) 1105 (.disp 1104 32 0) (.imm 1) (.imm 0)) by rfl)) hv
  cases h5; cases g3; cases g5
  rw [h6] at g1; cases g1
  simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at g2
  rw [show W.ρ t i 117153 % 2 = n % 2 by omega, mb_own W.set t (by unfold smBytes; omega) (by omega)] at g2
  cases g2
  have hc : c.1 = 1 := by have : mbCount (1 % 2 ^ 32) = some ⟨1, by decide⟩ := rfl; rw [this] at g4; cases g4; rfl
  exact ⟨u, h1, by rw [g6, hc]; rfl⟩

/-- **The matrix unit signals that the round's last work is done**, to both blocks. -/
theorem last_rec {t : Thread k} {i : Nat} (hpc : W.pc t i = 2364) (hi : i < (W.runs t).length) (hp : W.Past t i) {rc : Rec} (hr : (W.runs t)[i]? = some rc) (hv : Valid (env k t) (W.st t i) rc (W.st t (i + 1))) :
    (wp t = 6 ∧ rk t = 0) ∧ ∃ n u0 u1, rnd W t i = n + 1 ∧ stp W t i = begins W t.1 (n + 1) ∧ rc = ⟨[[.issue .commit, .issue .commit]], [[.signal (mb k (ld t.1 + 0) (229568 + 8 * (n % 2))) (.mb 1 0) u0], [.signal (mb k (ld t.1 + 1) (229568 + 8 * (n % 2))) (.mb 1 0) u1]]⟩ := by
  have hL : (2364, 129187, mmL) ∈ accLp := by simp [accLp]
  obtain ⟨-, -, -, -, -, h4, -⟩ := acc_role hL hi hp hpc
  have h4 := h4 rfl
  obtain ⟨n, h1, h2⟩ := acc_count hL hi hp hpc
  refine ⟨h4, n, ?_⟩
  obtain ⟨a, h5, h6⟩ := acc_place (p := 2364) (neg := false) (b := 229568) (v := 129187) (by decide) hi hp hpc
  simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at h6
  rw [show W.ρ t i 129187 % 2 = n % 2 by omega] at h6
  obtain ⟨u0, u1, h7⟩ := signals (p := 2364) (by decide) hi hp hpc hr hv h5 h6 (by unfold smBytes; omega) (by omega)
  have hs : standAt (walkOf (wp t) (rk t)).T (W.pc t i) = some (.by_ [129440, 129441] (fun M => [M - 2]) 2) := by rw [h4.1, h4.2, hpc]; rfl
  obtain ⟨n', x, h0, h8, -, h9⟩ := stands ⟨by omega, by omega⟩ hi.le hp (by rw [hpc]; decide) hs
  obtain rfl : n = n' := by omega
  have h8 : x = lenAt W t.1 n - 2 := List.mem_singleton.1 h8
  have := len_two W t.1 n
  exact ⟨u0, u1, h1, by rw [h9]; simp only [begins, stepsTo]; omega, h7⟩
end World
end Lachesis.MegaMoeEightGpus
