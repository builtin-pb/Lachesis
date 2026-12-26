import Kernels.MegaMoe.OwnCross
import Kernels.MegaMoe.Late

/-! # The first warps' barriers are set up before what follows the opening -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

theorem at135 : line 135 = (none, .mbInit (.disp 111 32 0) (.reg 112)) ∧ isAt 135 (.disp 111 32 0) [] (fun _ r l _ => sa r (205632 + 8 * l)) = true ∧ isAt 135 (.reg 112) [] (fun _ _ _ _ => 1) = true ∧ roleAt 135 = 12 ∧ headOf 135 = 130 ∧ predT 130 = [128] ∧
    line 128 = (some (107, true), .bra 130) ∧ look (bankAt 128) 107 = some (.binary (.setp .lt 32 false) (.unary .mov (.var 2)) (.lit 4)) := by decide +kernel
theorem way240 : predT 240 = [126, 137, 142, 147, 149, 154, 239] ∧ (∀ p ∈ [126, 142, 147, 149, 154, 239], ∀ q < 2, (roleAt p).testBit (2 * 1 + q) = false) ∧ headOf 137 = 136 ∧ predT 136 = [129, 135] ∧ headOf 129 ≤ 128 := by decide +kernel
theorem once135 : ∀ q < len, potOk (tab [(0, 126, 0), (127, 129, 0), (130, 136, 0)]) [(135, 1)] q = true := tab_ok (by decide +kernel)

namespace World
/-- The line that sets up the first warps' barriers. -/
theorem init_row {u : Thread k} {i : Nat} (hi : i < (W.runs u).length) (hp : W.Past u i) (hpc : W.pc u i = 135) :
    wp u = 1 ∧ ln u < 4 ∧ ∃ n : MbCount, n.1 = 1 ∧ (W.runs u)[i] = ⟨[[.acc ⟨mb u.1 (205632 + 8 * ln u), .fresh n⟩]], []⟩ := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := at135
  have hw : wp u = 1 := by
    have h := role hi hp (by omega)
    rw [hpc, a4] at h
    exact (by decide : ∀ w < 16, ∀ r < 2, (12 : Nat).testBit (2 * w + r) = true → w = 1) _ (W.wp_lt u) _ (rk_lt u) h
  have hln : ln u < 4 := by
    obtain ⟨m1, -⟩ := at_head W (q := 130) hi.le hpc (by decide) a5 (by decide)
    obtain ⟨m, hm⟩ : ∃ m, i - (135 - 130) = m + 1 := by
      cases h : i - (135 - 130) with
      | zero => rw [h] at m1; exact absurd ((W.way u).pc0.symm.trans m1) (by decide)
      | succ m => exact ⟨m, rfl⟩
    rw [hm] at m1
    have hpr := came_from W (by omega) m1 (by decide) (by decide +kernel)
    rw [a6, List.mem_singleton] at hpr
    have h1 := (took_br (by omega) hpr a7 a8).1 (by rw [m1]; decide)
    simp only [Term.eval, op_mov, ln_num (show m ≤ (W.runs u).length by omega)] at h1
    by_contra h2
    refine h1 ?_
    have h3 := ln_lt u
    rw [op_lt, Nat.mod_eq_of_lt (by omega : ln u < 2 ^ 32), ite_eq_right (by omega)]
  have N := W.nx (List.getElem?_eq_getElem hi)
  have hl' : line (W.st u i).pc = _ := (congrArg line hpc).trans a1
  have v1 := val hi hp hpc (by omega) _ _ a2 (fun _ => rfl)
  have v2 := val hi hp hpc (by omega) _ _ a3 (fun _ => rfl)
  have hmb := mb_own W.set u (o := 205632 + 8 * ln u) (by unfold smBytes; omega) (by omega)
  have hcnt : mbCount (1 % 2 ^ 32) = some ⟨1, by decide⟩ := rfl
  have hstep : ∀ told pick, (Instr.mbInit (.disp 111 32 0) (.reg 112) : Instr Nat).step (env k d u) (W.st u i) told pick = some (⟨[[.acc ⟨mb u.1 (205632 + 8 * ln u), .fresh ⟨1, by decide⟩⟩]], []⟩, (W.st u i).adv) := fun told pick => by
    exact bind_eq v1 (bind_eq hmb (bind_eq v2 (bind_eq hcnt rfl)))
  have hv := N.takes (N.valid_of hl' (hstep ⟨fun _ => .num 0, fun _ _ => .num 0, fun _ => none⟩ .all))
  obtain ⟨told, pick, h7⟩ := N.step_of hl' hv
  rw [hstep] at h7
  exact ⟨hw, hln, _, rfl, (Prod.mk.inj (Option.some.inj h7)).1.symm⟩

/-- One lane sets up one of them, once. -/
theorem init_row_once {u u' : Thread k} {i i' : Nat} (hu : u.1 = u'.1) (hl : ln u = ln u') (hi : i < (W.runs u).length) (hp : W.Past u i) (hpc : W.pc u i = 135) (hi' : i' < (W.runs u').length) (hp' : W.Past u' i') (hpc' : W.pc u' i' = 135) : u = u' ∧ i = i' := by
  obtain rfl : u = u' := thr_ext (congrArg Fin.val hu) ((init_row hi hp hpc).1.trans (init_row hi' hp' hpc').1.symm) hl
  have zero : ∀ {j : Nat}, j < (W.runs u).length → W.pc u j = 135 → cnt (W.st u) 135 j = 0 := fun h1 h3 => by
    have := (W.way u).pot once135 h1.le (a := 0) ((W.way u).pc_lt h1) (by rw [show (W.st u _).pc = 135 from h3]; decide)
    simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this; omega
  exact ⟨rfl, (W.way u).visit_eq hpc hpc' ((zero hi hpc).trans (zero hi' hpc').symm)⟩

/-- **The first warps' barriers are set up before what follows the opening.** -/
theorem inited_row {e : W.E} {t : Thread k} {i j : Nat} {y : Ev Loc} (he : W.H.ev e = .own t (t, i) j y) (h : 242 ≤ W.pc t i) {c w : Nat} (hc : ld c = ld t.1) (hw : w < 4) :
    ∃ (u : Thread k) (iz : Nat) (z : W.E) (n : MbCount), u.1.val = c ∧ ln u = w ∧ W.pc u iz = 135 ∧ iz < (W.runs u).length ∧ W.Past u iz ∧ W.H.ev z = .own u (u, iz) 0 (.acc ⟨mb c (205632 + 8 * w), .fresh n⟩) ∧ n.1 = 1 ∧
      ∃ (b : W.E) (ib : Nat) (v' : Val), ib < i ∧ W.pc t ib = 241 ∧ W.H.ev b = .own t (t, ib) 2 (.acc ⟨[.cround (ld t.1) 1], .read (.strong .acquire .cluster) (.wait (.reached 1024)) v'⟩) ∧ W.H.BasePath z b := by
  have hc1 : c < 148 := by have := W.set.cta t; unfold ld at hc; omega
  obtain ⟨u, h1, h2, h3⟩ := thread W c 1 w hc1 (by decide) (by omega)
  obtain ⟨a, b, iu, it, v, v', h4, h5, h6, h7, h8, -, h9⟩ := dawned he h (u := u) (by rw [h1]; exact hc)
  have hpa := past_of h7
  have hiu := ev_lt h7
  obtain ⟨b1, b2, b3, b4, b5⟩ := way240
  obtain ⟨-, -, -, -, -, -, a7, a8⟩ := at135
  have pre : ∀ {j q : Nat}, W.pc u j = q → 0 < q → ∃ m, j = m + 1 := fun {j q} hj hq => by
    cases j with
    | zero => have := (W.way u).pc0.symm.trans hj; omega
    | succ m => exact ⟨m, rfl⟩
  obtain ⟨m, rfl⟩ := pre h5 (by decide)
  have p1 := came_from W (by omega) h5 (by decide) (by decide +kernel)
  rw [b1] at p1
  have p1 : W.pc u m = 137 := by
    by_contra hne
    have h10 := b2 (W.pc u m) (by simp only [List.mem_cons, List.not_mem_nil, or_false] at p1 ⊢; omega) (rk u) (rk_lt u)
    have h11 := role (W := W) (t := u) (i := m) (by omega) (hpa.mono (by omega)) (by simp only [List.mem_cons, List.not_mem_nil, or_false] at p1; omega)
    rw [h2, h10] at h11; cases h11
  obtain ⟨p2, -⟩ := at_head W (q := 136) (show m ≤ (W.runs u).length by omega) p1 (by decide) b3 (by decide)
  obtain ⟨m2, hm2⟩ := pre p2 (by decide)
  rw [hm2] at p2
  have p3 := came_from W (by omega) p2 (by decide) (by decide +kernel)
  rw [b4] at p3
  simp only [List.mem_cons, List.not_mem_nil, or_false] at p3
  rcases p3 with p3 | p3
  · exfalso
    obtain ⟨q1, q2, q3, q4⟩ := (W.way u).at_ (q := 128) (show m2 ≤ (W.runs u).length by omega) p3 (by decide) b5 (by decide)
    have h10 := (took_br q3 q2 a7 a8).2 (by change W.pc u (m2 - (129 - 128) + 1) = _ at q4; rw [q4]; decide)
    simp only [Term.eval, op_mov, ln_num (show m2 - (129 - 128) ≤ (W.runs u).length by omega)] at h10
    rw [op_lt, h3, Nat.mod_eq_of_lt (by omega : w < 2 ^ 32), ite_eq_left (by omega)] at h10
    cases h10
  · have hiz : m2 < (W.runs u).length := by omega
    obtain ⟨-, -, n, hn, hrc⟩ := init_row hiz (hpa.mono (by omega)) p3
    obtain ⟨z, hz⟩ := hpa m2 (by omega) ((own_of (List.getElem?_eq_getElem hiz)).2 (by rw [hrc]; rfl) : ownAt W.runs u m2 0 0 = some (.acc ⟨mb u.1 (205632 + 8 * ln u), .fresh n⟩))
    refine ⟨u, m2, z, n, h1, h3, p3, hiz, hpa.mono (by omega), by rw [hz, h1, h3], hn, b, it, v', h4, h6, h8, ?_⟩
    exact (path hz h7 (.inl (by omega)) (by simp [Exec.tcgen05, hz]) (by simp [Exec.tcgen05, h7])).trans h9
end World
end Lachesis.MegaMoe
