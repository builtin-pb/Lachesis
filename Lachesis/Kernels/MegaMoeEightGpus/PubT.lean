import Kernels.MegaMoeEightGpus.Turns

/-! # What the scheduler tells of a task

It stores a task's eight words in two halves, from one standing; the end is told in the same way, by eight zeros. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

/-- The rows of tile `m` of the shared expert, whose rows line `q` gave: 192, or those left. -/
def leftT (m q : Nat) : Term := .binary (.min 32 false) (.ternary (.madLo 32) (.var m) (.lit 4294967104) (.var (ans q 0))) (.lit 192)
/-- The words of a task by the line of its first half: its kind, expert, tile among the expert's, slice; its tile, rows, and the matrix's rows and columns. In turn: the shared expert's first product; its second, told before the experts' and behind them; an expert's; the end. -/
def taskT8 : List (Nat × List Term) := [
  (1199, [.lit 3, .lit 0, .var 116385, .var 116386, .var 116385, leftT 116385 1109, .lit 6144, .lit 7168]),
  (2703, [.lit 4, .lit 0, .var 135841, .var 135842, .var 135841, leftT 135841 1109, .lit 7168, .lit 3072]),
  (3107, [.var 140707, .var 140712, .var 140713, .var 140709, .var 140710, .var 140714, .var 140706, .var 140705]),
  (3203, [.lit 4, .lit 0, .var 142497, .var 142498, .var 142497, leftT 142497 3118, .lit 7168, .lit 3072]),
  (3229, [.lit 0, .lit 0, .lit 0, .lit 0, .lit 0, .lit 0, .lit 0, .lit 0])]
/-- What a store's four words are at its line. -/
def storesT (p : Nat) : List (Option Term) := match line p with | (none, .stAsync 4 _ xs _) => xs.map (rd (bankAt p)) | _ => []

theorem onceT8 : onceIn schedTurns [1199, 2703, 3107, 3203, 3229] [(1200, 1211), (2704, 2715), (3108, 3118), (3204, 3215), (3230, 3249), (6486, 6487)] = true := by decide +kernel

variable {k : Job} {C : Calls} {W : World k C}
namespace World
/-- Word `x` of the task that the scheduler tells block `c` in turn `n` is `y`, from where it stood before the first half. -/
def Told8 (W : World k C) (c n x y : Nat) (u : Thread k) (iu : Nat) : Prop := iu < (W.runs u).length ∧ W.Past u iu ∧ ld u.1 + ln u = c ∧ u.1.val = ld c ∧ wp u = 7 ∧ W.tn u iu = n ∧
  ∃ T tm, (W.pc u iu, T) ∈ taskT8 ∧ T[x]? = some tm ∧ y = tm.eval (W.ρ u iu) % 2 ^ 32

/-- One standing a turn. -/
theorem told_one {c n x y x' y' : Nat} {u u' : Thread k} {iu iu' : Nat} (h : W.Told8 c n x y u iu) (h' : W.Told8 c n x' y' u' iu') : u = u' ∧ iu = iu' := by
  obtain ⟨h1, -, h3, h4, h5, h6, T, tm, h7, -⟩ := h
  obtain ⟨h1', -, h3', h4', h5', h6', T', tm', h7', -⟩ := h'
  have e0 : u.1.val = u'.1.val := h4.trans h4'.symm
  have e2 : u.2.val = u'.2.val := by
    have a : u.2.val / 32 = u'.2.val / 32 := h5.trans h5'.symm
    have b : u.2.val % 32 = u'.2.val % 32 := by unfold ln at h3 h3'; rw [e0] at h3; omega
    omega
  obtain rfl : u = u' := Prod.ext (Fin.ext e0) (Fin.ext e2)
  have key : ∀ q T, (q, T) ∈ taskT8 → q ∈ [1199, 2703, 3107, 3203, 3229] := fun q T h => by
    have : ∀ y ∈ taskT8, y.1 ∈ [1199, 2703, 3107, 3203, 3229] := by simp [taskT8]
    exact this _ h
  exact ⟨rfl, (W.way u).once_turn_eq onceT8 h1 h1' (key _ _ h7) (key _ _ h7') (h6.trans h6'.symm)⟩

end World
end Lachesis.MegaMoeEightGpus
