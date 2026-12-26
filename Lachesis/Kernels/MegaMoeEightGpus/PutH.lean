import Kernels.MegaMoeEightGpus.Put

/-! # The stores shown by hand

The clearing loops' places are exact (`Loops`, `Clear`). The scales between a tile's products lie by the tile and the slice of the task: the tile taken by 640 for an expert's, and below 11 for the shared one's. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-! ## 858, 873, 3273, 5176 -/

theorem line786 : line 786 = (some (603, true), .bra 829) ∧ look (bankAt 786) 603 = some (.binary (.setp .ne 32 false) (.unary .mov (.var 3)) (.lit 0)) ∧ predT 829 = [786] ∧ headOf 858 = 829 := by decide +kernel
theorem ok858 : ((gtaps (line 858).2).all fun y => (rd (bankAt 858) y.1).any fun t => Nat.ble y.2 33920 && (rngAt [(3, ⟨0, 1, 147, 1, 0⟩)] 858 [] t).any (·.le ⟨1, 33536, 33920 - y.2, 1, 0⟩)) = true := by decide +kernel
theorem cta_is (W : World k C) {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) : W.ρ t i 3 = t.1.val := by
  rw [((W.way t).inv hi).2.2 3 (by decide)]
  change ((env k t).start.regs 3).getD 0 = _
  rw [W.set.initial t]; rfl
/-- 858 clears the words of the ranks after the first block's. -/
theorem site858 {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 858) {y : Src Nat × Nat} (hy : y ∈ gtaps (line (W.pc t i)).2) {v : Nat} (hv : (W.st t i).val (env k t) y.1 = some v) : Site_ k C 1 33536 33920 v y.2 := by
  obtain ⟨a1, a2, a3, a4⟩ := line786
  have hc : 1 ≤ t.1.val := by
    obtain ⟨g1, -⟩ := at_head W hi.le hpc (by decide) a4 (by decide)
    obtain ⟨m, hm⟩ : ∃ m, i - (858 - 829) = m + 1 := by
      cases h : i - (858 - 829) with
      | zero =>
        rw [h] at g1
        have h1 : W.pc t 0 = (env k t).entry := (W.way t).pc0
        rcases (W.set.text t).cases with ⟨-, h2⟩ | ⟨-, h2⟩ <;> omega
      | succ m => exact ⟨m, rfl⟩
    rw [hm] at g1
    have hml : m < (W.runs t).length := by omega
    have hpr := came_from W hml g1 (by decide) (by decide) (by decide +kernel)
    rw [a3, List.mem_singleton] at hpr
    have h1 := (took_br hml hpr a1 a2).1 (by rw [g1]; decide)
    simp only [Term.eval, op_mov, op_ne, cta_is W hml.le] at h1
    by_contra h2
    rw [show t.1.val = 0 by omega] at h1; exact h1 (by decide)
  have N := W.nx (List.getElem?_eq_getElem hi)
  obtain ⟨tm, h4, h5⟩ := (Option.any_eq_true _ _).1 (List.all_eq_true.1 ok858 y (hpc ▸ hy))
  rw [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at h5
  obtain ⟨r, h6, h7⟩ := (Option.any_eq_true _ _).1 h5.2
  have hv' := rd_ok N.win N.lt32 N.on.2 (by rw [show (W.st t i).pc = 858 from hpc]; exact h4)
  rw [hv] at hv'
  have K := known (T := [(3, ⟨0, 1, 147, 1, 0⟩)]) hi hp (by omega) (fun _ _ => rfl) (fit hi.le hp (by omega)).1.small fun x hx => by
    rw [List.mem_singleton] at hx; subst hx
    rw [cta_is W hi.le]; exact inIv_of (starts_ok W t) hc (by have := W.set.cta t; omega) Nat.modEq_one
  rw [hpc] at K
  rw [Option.some.inj hv']
  exact site_of h5.1 (.inl rfl) W.set (le_ok (K.at_ (starts_ok W t) (by simp) h6) h7)

theorem dead873 : ((consAt textG 873).any fun c => Nat.blt c.hi c.lo) = true := by decide +kernel
/-- Nobody comes to 873: no statistics are asked for. -/
theorem never873 {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) : W.pc t i ≠ 873 := by
  intro hpc
  obtain ⟨c, h3, h4⟩ := List.any_eq_true.1 dead873
  rw [blt_dec, decide_eq_true_eq] at h4
  obtain ⟨c0, h5, h6⟩ := List.mem_flatMap.1 h3
  have K := known (T := textG) hi hp (by omega) (fun _ _ => rfl) (fit hi.le hp (by omega)).1.small (given_in textG_ok i hi.le (owed_text hi.le hp))
  rw [hpc] at K
  have := K.cons (starts_ok W t) (pos := false) (by simp [K.past c0 h5]) c h6
  have := this.1.trans this.2
  omega

def adr3273 : Term := .binary (.add 32) (.binary (.shl 32) (.binary (.add 32) (.var 284) (.lit 4294967288)) (.lit 5)) (.unary .mov (.var 2))
theorem line3268 : line 3268 = (some (2574, true), .bra 3274) ∧ look (bankAt 3268) 2574 = some (.unary (.not 1) (.binary (.and 1) (.binary (.setp .eq 32 false) (.unary .mov (.var 3)) (.lit 0)) (.binary (.setp .lt 32 false) adr3273 (.lit 8)))) ∧ headOf 3273 ≤ 3268 ∧
    gtaps (line 3273).2 = [(.disp 2577 64 0, 8)] ∧ rd (bankAt 3273) (.disp 2577 64 0) = some (.disp (.binary (.add 64) (.binary (.add 64) (.var 1036) (.binary (.mulWide 32 false) adr3273 (.lit 8))) (.lit 128)) 64 0) := by decide +kernel
theorem site3273 {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 3273) {y : Src Nat × Nat} (hy : y ∈ gtaps (line (W.pc t i)).2) {v : Nat} (hv : (W.st t i).val (env k t) y.1 = some v) : Site_ k C 1 128 192 v y.2 := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := line3268
  rw [hpc, a4, List.mem_singleton] at hy; subst hy
  have N := W.nx (List.getElem?_eq_getElem hi)
  have hv' := rd_ok N.win N.lt32 N.on.2 (by rw [show (W.st t i).pc = 3273 from hpc]; exact a5)
  have hc := (W.way t).passed1 (i := i) (p := 3273) (q := 3268) (r := 2574) (u := 3274) hi.le hpc (by decide) a3 (by decide) a1 a2 (by decide +kernel)
  rw [hv, show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval] at hv'
  have hb : (W.ρ t i 1036) = C.buffer k.r k.r := buf_at hi.le hp (by omega) (by change W.pc t i < 6503; omega)
  obtain ⟨-, h64, -⟩ := buf_room W W.set.gpu
  change _ + 3699186432 ≤ _ at h64
  simp only [Term.eval, op_add, op_wide32, hb] at hv'
  simp only [Term.eval, op_lt] at hc
  have hx : adr3273.eval (W.ρ t i) % 2 ^ 32 < 8 := by
    by_contra hx
    rw [ite_eq_right (by simpa using hx)] at hc
    simp only [op_and, Nat.and_zero, Nat.zero_mod] at hc
    exact absurd hc (by decide)
  generalize adr3273.eval (W.ρ t i) % 2 ^ 32 = x at *
  refine ⟨k.r, W.set.gpu, fun _ => rfl, 128 + 8 * x, ?_, by omega, by omega⟩
  rw [Option.some.inj hv']; omega

theorem line5171 : line 5171 = (some (4596, true), .bra 5178) ∧ look (bankAt 5171) 4596 = some (.binary (.setp .lt 32 false) (.var 27604) (.lit 3)) ∧ headOf 5176 ≤ 5171 ∧
    gtaps (line 5176).2 = [(.disp 4599 64 0, 4)] ∧ rd (bankAt 5176) (.disp 4599 64 0) = some (.disp (.binary (.add 64) (.binary (.add 64) (.var 1036) (.binary (.mulWide 32 false) (.var 27612) (.lit 4))) (.lit 21009152)) 64 0) := by decide +kernel
theorem site5176 {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 5176) {y : Src Nat × Nat} (hy : y ∈ gtaps (line (W.pc t i)).2) {v : Nat} (hv : (W.st t i).val (env k t) y.1 = some v) : Site_ k C 1 21009152 21009196 v y.2 := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := line5171
  rw [hpc, a4, List.mem_singleton] at hy; subst hy
  have N := W.nx (List.getElem?_eq_getElem hi)
  have hv' := rd_ok N.win N.lt32 N.on.2 (by rw [show (W.st t i).pc = 5176 from hpc]; exact a5)
  have hc := (W.way t).passed1 (i := i) (p := 5176) (q := 5171) (r := 4596) (u := 5178) hi.le hpc (by decide) a3 (by decide) a1 a2 (by decide +kernel)
  rw [hv, show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval] at hv'
  have hb : (W.ρ t i 1036) = C.buffer k.r k.r := buf_at hi.le hp (by omega) (by change W.pc t i < 6503; omega)
  obtain ⟨-, h64, -⟩ := buf_room W W.set.gpu
  change _ + 3699186432 ≤ _ at h64
  simp only [Term.eval, op_add, op_wide32, hb] at hv'
  simp only [Term.eval, op_lt] at hc
  have h3 : 3 ≤ W.ρ t i 27604 := by
    by_contra h3; rw [ite_eq_left (by omega)] at hc; cases hc
  have h10 := (last_unit i hi.le hp).2 (by omega) h3
  generalize W.ρ t i 27612 = x at *
  refine ⟨k.r, W.set.gpu, fun _ => rfl, 21009152 + 4 * x, ?_, by omega, by omega⟩
  rw [Option.some.inj hv']; omega
end Lachesis.MegaMoeEightGpus
