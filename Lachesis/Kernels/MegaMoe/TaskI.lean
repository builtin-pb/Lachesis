import Kernels.MegaMoe.LackJ
import Kernels.MegaMoe.LackR
import Kernels.MegaMoe.LackB
import Kernels.MegaMoe.LackS

/-! # Who halts among the tasks halts at a gate, or for the letter that the gate holds back

The least halt that is neither would lack something of a warp that halts earlier: in a round of its pair before which tasks of the second matrix were of lower blocks only (`hi`), or, that being equal, earlier in its pair's order (`lam`). -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

namespace World
/-- One more than the highest block of a second-matrix task that a pair has had before round `m`. -/
noncomputable def hi (W : World k d C) (c m : Nat) : Nat := sSup {x | ∃ n < m, ∃ b s, Job W c n 2 b s ∧ x = b + 1}
theorem hi_bdd (c m : Nat) : BddAbove {x | ∃ n < m, ∃ b s, Job W c n 2 b s ∧ x = b + 1} := ⟨88, fun x ⟨n, _, b, s, h, e⟩ => by have := job_low h (by decide); omega⟩
theorem hi_le {c m b : Nat} (h : ∀ n < m, ∀ b' s, Job W c n 2 b' s → b' < b) : hi W c m ≤ b := by
  rcases Set.eq_empty_or_nonempty {x | ∃ n < m, ∃ b s, Job W c n 2 b s ∧ x = b + 1} with h0 | h0
  · unfold hi; rw [h0]; simp
  · exact csSup_le h0 fun x ⟨n, hn, b', s, hj, e⟩ => by have := h n hn b' s hj; omega
theorem hi_mono {c m m' : Nat} (h : m ≤ m') : hi W c m ≤ hi W c m' := by
  rcases Set.eq_empty_or_nonempty {x | ∃ n < m, ∃ b s, Job W c n 2 b s ∧ x = b + 1} with h0 | h0
  · unfold hi; rw [h0]; simp
  · exact csSup_le_csSup (hi_bdd c m') h0 fun x ⟨n, hn, h⟩ => ⟨n, by omega, h⟩
theorem hi_ge {c m n b s : Nat} (hn : n < m) (h : Job W c n 2 b s) : b + 1 ≤ hi W c m := le_csSup (hi_bdd c m) ⟨n, hn, b, s, h, rfl⟩

/-- The rounds of its pair that count for a halting thread. -/
def mm (W : World k d C) (t : Thread k) (i : Nat) : Nat :=
  if wp t = 7 then (if W.pc t i = 1270 ∨ W.pc t i = 2725 then cnt (W.st t) 1270 i else cnt (W.st t) 1270 i - 1) else rnd W t i
/-- Where a halt stands in its pair's order: ten thousand to a step. -/
def lam (W : World k d C) (t : Thread k) (i : Nat) : Nat :=
  if wp t = 7 then (if W.pc t i = 1270 ∨ W.pc t i = 2725 then 160000 * cnt (W.st t) 1270 i else 160000 * (cnt (W.st t) 1270 i - 1) + 1)
  else if W.pc t i = (lp t).K then 160000 * rnd W t i + 155000
  else if wp t < 6 then 10000 * stp W t i + 160000
  else if wp t = 6 then (if W.pc t i = 2096 then 160000 * rnd W t i - 100 else if W.pc t i = 2343 then 160000 * rnd W t i + 159900 else 10000 * stp W t i + 160200 - 100 * rk t)
  else 160000 * rnd W t i + 150300 + W.pc t i

theorem Kpc (t : Thread k) : (wp t = 4 → (lp t).K = 1377) ∧ (wp t = 5 → (lp t).K = 1686) ∧ (wp t = 6 → rk t = 0 → (lp t).K = 2066) ∧ (wp t = 6 → rk t = 1 → (lp t).K = 2444) ∧ (8 ≤ wp t → (lp t).K = 2918) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h h' => ?_, fun h h' => ?_, fun h => ?_⟩ <;> unfold lp lpOf
  · rw [h]; rfl
  · rw [h]; rfl
  · rw [h, h']; rfl
  · rw [h, h']; rfl
  · rw [show Nat.beq (wp t) 4 = false by rw [beq_dec]; simp; omega, show Nat.beq (wp t) 5 = false by rw [beq_dec]; simp; omega, show Nat.beq (wp t) 6 = false by rw [beq_dec]; simp; omega]; rfl

variable (S : W.Stopped)
include S

theorem lam_load {t : Thread k} {i g : Nat} (h : W.Real t i) (hw : wp t = 4 ∨ wp t = 5) (hg : stp W t i ≤ g) : lam W t i ≤ 10000 * g + 160000 ∧ 16 * mm W t i ≤ g + 16 ∧ (W.pc t i = (lp t).K → 16 * rnd W t i ≤ g) := by
  have h7 : wp t ≠ 7 := by omega
  have h6 : wp t < 6 := by omega
  unfold lam mm
  rw [ite_eq_right h7, ite_eq_right h7]
  rcases real_at S h with ⟨hs, -⟩ | ⟨hc, ⟨hp, hst⟩ | ⟨hne, h1, hp⟩⟩
  · exact absurd hs.1 h7
  · have := hst (by omega)
    rw [ite_eq_left hp]; exact ⟨by omega, by omega, fun _ => by omega⟩
  · rw [ite_eq_right hne, ite_eq_left h6]
    refine ⟨by omega, ?_, fun h => absurd h hne⟩
    rcases hp with ⟨-, -, h2, -⟩ | ⟨-, -, h2, -⟩ | ⟨h2, -⟩ | ⟨h2, -⟩ <;> omega
theorem lam_mat {t : Thread k} {i g : Nat} (h : W.Real t i) (hw : wp t = 6) (hg : stp W t i ≤ g) (hp : W.pc t i ≠ 2343) : lam W t i ≤ 10000 * g + 160200 - 100 * rk t ∧ 16 * mm W t i ≤ g + 16 ∧ (W.pc t i = (lp t).K → 16 * rnd W t i ≤ g) := by
  have h7 : wp t ≠ 7 := by omega
  have hr : rk t < 2 := rk_lt t
  unfold lam mm
  rw [ite_eq_right h7, ite_eq_right h7]
  rcases real_at S h with ⟨hs, -⟩ | ⟨hc, ⟨hp', hst⟩ | ⟨hne, h1, hp'⟩⟩
  · exact absurd hs.1 h7
  · have := hst (by omega)
    rw [ite_eq_left hp']; exact ⟨by omega, by omega, fun _ => by omega⟩
  · rw [ite_eq_right hne, ite_eq_right (by omega), ite_eq_left hw, ite_eq_right hp]
    refine ⟨?_, ?_, fun h => absurd h hne⟩
    · split
      · rcases hp' with ⟨-, h2, h3, -⟩ | ⟨h2, -⟩ | ⟨-, -, -, h2⟩ | ⟨h2, -⟩
        · rename_i h4; rw [h4] at h2; exact absurd h2 (by decide)
        all_goals omega
      · omega
    · rcases hp' with ⟨-, -, h2, -⟩ | ⟨h2, -⟩ | ⟨-, -, -, h2⟩ | ⟨h2, -⟩ <;> omega

theorem lam_epi {t : Thread k} {i : Nat} (h : W.Real t i) (hw : 8 ≤ wp t) : mm W t i = rnd W t i ∧ (W.pc t i = 2918 ∧ lam W t i = 160000 * rnd W t i + 155000 ∨ W.pc t i ≠ 2918 ∧ lam W t i = 160000 * rnd W t i + 150300 + W.pc t i ∧ W.pc t i ≤ 5393) := by
  have h7 : wp t ≠ 7 := by omega
  have hK := (Kpc t).2.2.2.2 hw
  unfold lam mm
  rw [ite_eq_right h7, ite_eq_right h7, hK]
  refine ⟨rfl, ?_⟩
  by_cases hp : W.pc t i = 2918
  · exact .inl ⟨hp, ite_eq_left hp⟩
  · refine .inr ⟨hp, by rw [ite_eq_right hp, ite_eq_right (by omega), ite_eq_right (by omega)], ?_⟩
    rcases real_at S h with ⟨hs, -⟩ | ⟨-, ⟨hp', -⟩ | ⟨-, -, ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h | h | h⟩⟩⟩
    · exact absurd hs.1 h7
    · rw [hK] at hp'; exact absurd hp' hp
    · omega
    · omega
    · omega
    · omega
    · omega
    · exact (by decide : ∀ p ∈ barsE, p ≤ 5393) _ h

/-- **Who halts among the tasks halts at a gate, or for the letter that its pair's gate holds back.** -/
theorem gates_only : ∀ (H L : Nat) {t : Thread k} {i : Nat}, W.Real t i → hi W (ld t.1) (mm W t i) = H → lam W t i = L →
    (∃ n, W.AtGate t i n) ∨ Con t ∧ W.pc t i = (lp t).K ∧ ∃ u iu, W.Real u iu ∧ ld u.1 = ld t.1 ∧ W.AtGate u iu (rnd W t i) := by
  intro H
  induction H using Nat.strong_induction_on with
  | _ H ihH =>
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ihL =>
  intro t i h hH hL
  -- an earlier halt of a hearing warp, in a round whose letter is posted, is none
  have no : ∀ {u iu}, W.Real u iu → Con u → (hi W (ld u.1) (mm W u iu) < H ∨ hi W (ld u.1) (mm W u iu) ≤ H ∧ lam W u iu < L) → (W.pc u iu = (lp u).K → ∃ y, Posted W (ld u.1) (rnd W u iu) 0 y) → False := fun {u iu} hu hcu hlt hpo => by
    have : (∃ n, W.AtGate u iu n) ∨ Con u ∧ W.pc u iu = (lp u).K ∧ ∃ v iv, W.Real v iv ∧ ld v.1 = ld u.1 ∧ W.AtGate v iv (rnd W u iu) := by
      rcases hlt with h1 | ⟨h1, h2⟩
      · exact ihH _ h1 _ hu rfl rfl
      · rcases Nat.lt_or_eq_of_le h1 with h1 | h1
        · exact ihH _ h1 _ hu rfl rfl
        · exact ihL _ h2 hu h1 rfl
    rcases this with ⟨n, hg⟩ | ⟨-, h2, v, iv, h3, h4, h5⟩
    · exact hcu.2 hg.1.1
    · obtain ⟨y, hy⟩ := hpo h2
      exact gate_unposted S h3 h5 (h4 ▸ hy)
  rcases real_at S h with ⟨hs, hp⟩ | ⟨hc, hp⟩
  · -- a scheduler
    by_cases hp' : W.pc t i = 1270 ∨ W.pc t i = 2725
    · exfalso
      obtain ⟨u, iu, g1, g2, g3, g4⟩ := lack_free S h hs hp' rfl
      have hu7 : wp u ≠ 7 := g2.2
      have hK := Kpc u
      have e1 : mm W t i = cnt (W.st t) 1270 i := by unfold mm; rw [ite_eq_left hs.1, ite_eq_left hp']
      have e2 : lam W t i = 160000 * cnt (W.st t) 1270 i := by unfold lam; rw [ite_eq_left hs.1, ite_eq_left hp']
      have e3 : mm W u iu = rnd W u iu := by unfold mm; rw [ite_eq_right hu7]
      have hr : rnd W u iu < cnt (W.st t) 1270 i := by omega
      refine no g1 g2 (.inr ⟨?_, ?_⟩) fun _ => by rw [g3]; exact sched_posted S h hs hp' hr
      · rw [← hH, g3, e1, e3]; exact hi_mono hr.le
      · rw [← hL, e2]
        unfold lam
        rw [ite_eq_right hu7]
        rcases real_at S g1 with ⟨hs', -⟩ | ⟨-, ⟨hp2, hst⟩ | ⟨hne, h1, hp2⟩⟩
        · exact absurd hs'.1 hu7
        · rw [ite_eq_left hp2]
          rcases g4 with g4 | ⟨h8, g4, g5⟩
          · omega
          · rw [hK.2.2.2.2 h8] at hp2; omega
        · rw [ite_eq_right hne]
          have hpl : 8 ≤ wp u → W.pc u iu ≤ 5393 := fun h8 => by
            rcases hp2 with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h | h | h⟩
            · omega
            · omega
            · omega
            · omega
            · omega
            · exact (by decide : ∀ p ∈ barsE, p ≤ 5393) _ h
          split
          · rcases hp2 with ⟨-, -, h2, h3, -⟩ | ⟨-, -, h2, h3⟩ | ⟨h2, -⟩ | ⟨h2, -⟩ <;> rcases g4 with g4 | ⟨h8, g4, g5⟩ <;> omega
          · split
            · split
              · omega
              · split
                · rcases g4 with g4 | ⟨h8, g4, g5⟩ <;> omega
                · rcases hp2 with ⟨-, -, h2, h3, -⟩ | ⟨h2, -⟩ | ⟨-, -, h2, -⟩ | ⟨h2, -⟩ <;> rcases g4 with g4 | ⟨h8, g4, g5⟩ <;> omega
            · have := hpl (by have := g2.1; omega)
              rcases g4 with g4 | ⟨h8, g4, g5⟩ <;> omega
    · rcases hp with hp | hp | hp
      · exact absurd (.inl hp) hp'
      · exact absurd (.inr hp) hp'
      · exact .inl hp
  · rcases hp with ⟨hp, hst⟩ | ⟨hne, h1, hp⟩
    · -- for a letter
      obtain ⟨u, iu, g1, g2, g3, g4⟩ := lack_letter S h hc hp rfl
      rcases g4 with ⟨g4, g5⟩ | g4
      · exfalso
        have e1 : mm W u iu = cnt (W.st u) 1270 iu := by unfold mm; rw [ite_eq_left g2.1, ite_eq_left (.inl g4)]
        have e2 : lam W u iu = 160000 * cnt (W.st u) 1270 iu := by unfold lam; rw [ite_eq_left g2.1, ite_eq_left (.inl g4)]
        have h7 : wp t ≠ 7 := hc.2
        have e3 : mm W t i = rnd W t i := by unfold mm; rw [ite_eq_right h7]
        have e4 : lam W t i = 160000 * rnd W t i + 155000 := by unfold lam; rw [ite_eq_right h7, ite_eq_left hp]
        have hle : hi W (ld u.1) (mm W u iu) ≤ H := by rw [← hH, g3, e1, e3]; exact hi_mono g5
        have : (∃ n, W.AtGate u iu n) ∨ Con u ∧ W.pc u iu = (lp u).K ∧ ∃ v iv, W.Real v iv ∧ ld v.1 = ld u.1 ∧ W.AtGate v iv (rnd W u iu) := by
          rcases Nat.lt_or_eq_of_le hle with h1 | h1
          · exact ihH _ h1 _ g1 rfl rfl
          · exact ihL _ (by omega) g1 h1 rfl
        rcases this with ⟨n, -, h1, -⟩ | ⟨h1, -⟩
        · omega
        · exact h1.2 g2.1
      · exact .inr ⟨hc, hp, u, iu, g1, g3, g4⟩
    · exfalso
      obtain ⟨n0, n1, n2⟩ := no_lack S h
      have h7 : wp t ≠ 7 := hc.2
      have e3 : mm W t i = rnd W t i := by unfold mm; rw [ite_eq_right h7]
      have e4 : lam W t i = if wp t < 6 then 10000 * stp W t i + 160000
          else if wp t = 6 then (if W.pc t i = 2096 then 160000 * rnd W t i - 100 else if W.pc t i = 2343 then 160000 * rnd W t i + 159900 else 10000 * stp W t i + 160200 - 100 * rk t)
          else 160000 * rnd W t i + 150300 + W.pc t i := by unfold lam; rw [ite_eq_right h7, ite_eq_right hne]
      -- a halt of the same pair, in no later a round, earlier in the pair's order
      have same : ∀ {u iu}, W.Real u iu → Con u → ld u.1 = ld t.1 → mm W u iu ≤ rnd W t i → lam W u iu < L → (W.pc u iu = (lp u).K → rnd W u iu < rnd W t i) → False := fun {u iu} hu hcu hl h5 h6 h8 =>
        no hu hcu (.inr ⟨by rw [← hH, hl, e3]; exact hi_mono h5, h6⟩) fun hk => by rw [hl]; exact real_heard S h hc (h8 hk)
      rcases hp with ⟨hw, hp, h2, h3, h4⟩ | ⟨hw, hp, h2, h3⟩ | ⟨hw, hr, hp, h2⟩ | ⟨hw, hp⟩
      · -- for a stage
        have n96 : W.pc t i ≠ 2096 := fun h => by rw [h] at hp; exact absurd hp (by decide)
        have n43 : W.pc t i ≠ 2343 := fun h => by rw [h] at hp; exact absurd hp (by decide)
        have hr2 := rk_lt t
        by_cases hw6 : wp t = 6
        · rw [ite_eq_right (by omega), ite_eq_left hw6, ite_eq_right n96, ite_eq_right n43] at e4
          have ld5 : ∀ {u iu}, W.Real u iu → (wp u = 4 ∨ wp u = 5) → ld u.1 = ld t.1 → stp W u iu ≤ stp W t i → False := fun {u iu} g1 g2 g3 g4 => by
            obtain ⟨b1, b2, b3⟩ := lam_load S g1 g2 g4
            exact same g1 ⟨by omega, by omega⟩ g3 (by omega) (by omega) fun hk => by have := b3 hk; omega
          rcases (show rk t = 0 ∨ rk t = 1 by omega) with h0 | h0
          · obtain ⟨u, iu, g1, g2, g3, g4⟩ := lack_full0 S h ⟨hw6, h0⟩ hp
            rcases g2 with g2 | g2 | ⟨g2, g5⟩
            · exact ld5 g1 (.inl g2) g3 g4
            · exact ld5 g1 (.inr g2) g3 g4
            · obtain ⟨b1, b2, b3⟩ := lam_mat S g1 g2 g4 (fun h43 => by
                rcases real_at S g1 with ⟨hs, -⟩ | ⟨-, ⟨hp', -⟩ | ⟨-, -, ⟨-, h6, -⟩ | ⟨h6, -⟩ | ⟨-, h6, -⟩ | ⟨h6, -⟩⟩⟩
                · exact absurd hs.1 (by omega)
                · rw [(Kpc u).2.2.2.1 g2 g5] at hp'; omega
                · rw [h43] at h6; exact absurd h6 (by decide)
                all_goals omega)
              exact same g1 ⟨by omega, by omega⟩ g3 (by omega) (by rw [g5] at b1; omega) fun hk => by have := b3 hk; omega
          · obtain ⟨u, iu, g1, g2, g3, g4⟩ := lack_full1 S h ⟨hw6, h0⟩ hp
            exact ld5 g1 g2 g3 g4
        · rw [ite_eq_left (by omega)] at e4
          obtain ⟨u, iu, g1, g2, g3, g4, g5⟩ := lack_empty S h (by omega) hp
          obtain ⟨b1, b2, b3⟩ := lam_mat S g1 g2 (g := stp W t i - 5) (by omega) g5
          exact same g1 ⟨by omega, by omega⟩ g3 (by omega) (by omega) fun hk => by have := b3 hk; omega
      · -- for a slice
        obtain hp : W.pc t i = 1483 := by tauto
        obtain ⟨n, hn⟩ : ∃ n, rnd W t i = n + 1 := ⟨rnd W t i - 1, by omega⟩
        obtain ⟨b, s, hj⟩ := slice_job S h hp hn
        obtain ⟨u, iu, c', n', s', g1, g2, g3, g4, g5⟩ := lack_slice S h hp hn hj
        have hu7 : wp u ≠ 7 := by omega
        have e5 : mm W u iu = rnd W u iu := by unfold mm; rw [ite_eq_right hu7]
        have hc' : ld c' = c' := by rw [← g3]; unfold ld; omega
        refine no g1 ⟨by omega, hu7⟩ (.inl ?_) fun hk => ?_
        · have h5 : hi W (ld u.1) (mm W u iu) ≤ b := hi_le fun m hm b' s1 hj' => first_low (S := S) hj g4 (by omega) (g3 ▸ hj') (show ld (ld t.1) = ld t.1 by unfold ld; omega) hc'
          have h6 : b + 1 ≤ H := by rw [← hH, e3, hn]; exact hi_ge (Nat.lt_succ_self n) hj
          omega
        · rw [(Kpc u).2.2.2.2 g2] at hk
          rw [g3]; exact posted_down g4.1 (by tauto)
      · -- for an accumulator
        rw [ite_eq_right (by omega), ite_eq_left hw] at e4
        obtain ⟨n, hn, hn'⟩ : ∃ n, (W.pc t i = 2096 ∧ rnd W t i = n + 1 ∨ W.pc t i = 2343 ∧ rnd W t i = n) ∧ n ≤ rnd W t i := by
          rcases hp with hp | hp
          · exact ⟨rnd W t i - 1, .inl ⟨hp, by omega⟩, by omega⟩
          · exact ⟨_, .inr ⟨hp, rfl⟩, le_rfl⟩
        obtain ⟨u, iu, g1, g2, g3, g4⟩ := lack_acc S h hn
        obtain ⟨b1, b2⟩ := lam_epi S g1 g2
        have e5 : lam W t i ≥ 160000 * n + 159900 := by
          rw [e4]
          rcases hn with ⟨h3, h4⟩ | ⟨h3, h4⟩
          · rw [ite_eq_left h3]; omega
          · rw [ite_eq_right (by omega), ite_eq_left h3]; omega
        exact same g1 ⟨by omega, by omega⟩ g3 (by omega) (by omega) fun _ => by omega
      · -- the epilogue
        rw [ite_eq_right (by omega), ite_eq_right (by omega)] at e4
        rcases hp with hp | hp | hp
        · obtain ⟨n, hn⟩ : ∃ n, rnd W t i = n + 1 := ⟨rnd W t i - 1, by omega⟩
          obtain ⟨u, iu, g1, g2, g3, g4, g5⟩ := lack_products S h hp hn
          rcases g2 with g2 | ⟨g2, g6⟩
          · obtain ⟨b1, b2, b3⟩ := lam_load S g1 (.inl g2) g4
            exact same g1 ⟨by omega, by omega⟩ g3 (by omega) (by omega) fun hk => by have := b3 hk; omega
          · obtain ⟨b1, b2, b3⟩ := lam_mat S g1 g2 g4 g5
            exact same g1 ⟨by omega, by omega⟩ g3 (by omega) (by omega) fun hk => by have := b3 hk; omega
        · exact n2 hp
        · obtain ⟨u, iu, g1, g2, g3, g4⟩ := lack_bar S h hp
          obtain ⟨b1, b2⟩ := lam_epi S g1 g2
          have hb := (by decide : ∀ p ∈ barsE, 3427 ≤ p ∧ p ≤ 5393) _ hp
          refine same g1 ⟨by omega, by omega⟩ g3 (by omega) (by omega) fun hk => ?_
          rw [(Kpc u).2.2.2.2 g2] at hk
          omega
end World
end Lachesis.MegaMoe
