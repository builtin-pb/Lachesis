import Kernels.MegaMoe.OthersC

/-! # Nobody halts at the allocation, nor in the rest of the opening -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Exec.Ring

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {t u v : Thread k} {i j K n : Nat} {a : Access Loc Empty .thread}

theorem low_ptr : isAt 146 (.disp 116 32 0) [] (fun _ r _ _ => sa r 205936) = true ∧ ((List.range 32).all fun r => !(roleAt 146).testBit r || Nat.beq (r / 2) 3) = true ∧ ((List.range 32).all fun r => !(roleAt 5399).testBit r || Nat.beq (r / 2) 8) = true := by decide +kernel

namespace World
theorem last_unique {w w' : W.E} {l : Loc} (h : W.LastW w l) (h' : W.LastW w' l) : w = w' := by
  by_contra hne
  rcases W.ha.wf.co_total w w' h.1 h'.1 ⟨l, h.2.1, h'.2.1⟩ hne with hc | hc
  · exact h.2.2 w' h'.1 h'.2.1 hc
  · exact h'.2.2 w h.1 h.2.1 hc
theorem not_init_last {w w' : W.E} {l : Loc} (h : W.LastW w l) (hw : W.H.Writes w') (hl : W.H.In w' l) (hi : ¬W.H.IsInit w') : ¬W.H.IsInit w := fun h1 =>
  h.2.2 w' hw hl (W.ha.wf.co_init w w' h1 hw ⟨l, h.2.1, hl⟩ fun e => hi (e ▸ h1))
/-- Who waits at a byte is not answered by its last write. -/
theorem Halts.byte (S : W.Stopped) {l : Loc} {sm : Strength Rd} {c : Cond} {v : Val} (h : W.Halts t i j ⟨[l], .read sm (.wait c) v⟩) (h8 : (W.H.space l).bits = 8) {w : W.E} {n : Nat} (hw : W.LastW w l) (hf : W.H.fp w = [l]) (hv : W.H.wv w = .num n) (hn : n < 256) : c.eval (.num n) ≠ some true :=
  h.number S (fun l' hl => by rw [List.mem_singleton.1 hl]; exact h8) (by simp) hf hv (by simpa using hn) fun w' l' hl hw' => by rw [List.mem_singleton.1 hl] at hw'; exact last_unique hw' hw

theorem warp146 (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 146) : wp t = 3 := by
  have h := role hi hp (by rw [hpc]; decide)
  have h1 := List.all_eq_true.1 low_ptr.2.1 (2 * wp t + rk t) (List.mem_range.2 (by have := W.wp_lt t; have := rk_lt t; omega))
  rw [hpc] at h
  rw [h, Bool.not_true, Bool.false_or, Nat.beq_eq] at h1
  have := rk_lt t; omega
theorem mask146 (hw : wp t = 3) : (192 : Nat).testBit (2 * wp t + rk t) = true := by
  have := rk_lt t
  have h : 2 * wp t + rk t = 6 ∨ 2 * wp t + rk t = 7 := by omega
  rcases h with h | h <;> rw [h] <;> decide
theorem tab146 : tabX 192 [] w146 [(146, 1)] = true := (Bool.and_eq_true _ _ ▸ a146).1
theorem once146 (hi : i < (W.runs t).length) (hj : j < (W.runs t).length) (hp : W.Past t i) (hq : W.Past t j) (h : W.pc t i = 146) (h' : W.pc t j = 146) : i = j := by
  have hw := warp146 hi hp h
  refine (W.way t).visit_eq h h' ?_
  rw [cnt_at (a := 0) tab146 (mask146 hw) shuns_nil hi hp (by rw [h]; rfl), cnt_at (a := 0) tab146 (mask146 hw) shuns_nil hj hq (by rw [h']; rfl)]

end World
end Lachesis.MegaMoe
