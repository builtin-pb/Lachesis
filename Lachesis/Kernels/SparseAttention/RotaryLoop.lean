import Kernels.SparseAttention.RotarySlots

/-! # The rotary tile loop

The signed counter reaches zero on the last tile. The cursor then
advances once more but that value is never used as an address. -/

namespace Lachesis.SparseAttention.Walk
open Front Flow Rotary

variable {k : KLaunch} {d : KDecoded} {th : Thread k}
  {n m r p i t l : Nat} {q : Tree}

private theorem nextTile (h : Setup k d) (hr : r < rows k) (ht : t < tiles k r)
    (hl : l < 64) (hi : i + tiles k r < 2^28)
    (cont : Walk (env k d th) n (if t+1 = tiles k r then 3194 else 3084) m
      (if t+1 = tiles k r then (3227,p%2)::(3228,i+tiles k r)::base k l
        else loop k l r p i (t+1)) q) :
    Walk (env k d th) (n+6) 3188 m (loop k l r p i t) q := by
  have T := h.ofText th
  have hm := h.tiles_le hr
  refine Go.alu T rfl rfl rfl rfl rfl (w := i+(t+1)) (by rw [a_add]; omega) ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := t+1) (by rw [a_add]; omega) ?_
  by_cases hz : t+1 = tiles k r
  · rw [ite_eq_left hz,ite_eq_left hz] at cont
    refine Go.alu T rfl rfl rfl rfl rfl (w := 0) (by rw [a_add]; omega) ?_
    refine Go.alu T rfl rfl rfl rfl rfl (w := 0) rfl ?_
    refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
    refine Go.past T rfl rfl rfl rfl ?_
    rw [hz]
    refine Go.sel ?_ cont
    repeat' first | exact True.intro | refine And.intro rfl ?_
  · rw [ite_eq_right hz,ite_eq_right hz] at cont
    have ha := h.area .ids
    simp only [Arr.size] at ha
    refine Go.alu T rfl rfl rfl rfl rfl (w := 2^32-(tiles k r-(t+1))) (by rw [a_add]; omega) ?_
    refine Go.alu T rfl rfl rfl rfl rfl (a_ne _ _) ?_
    refine Go.alu T rfl rfl rfl rfl rfl (w := cursor k r l (t+1)) ?_ ?_
    · rw [a_add]; unfold cursor Rotary.index; omega
    refine Go.taken T rfl rfl rfl (ind_ne.mpr (by omega)) ?_
    refine Go.sel ?_ cont
    repeat' first | exact True.intro | refine And.intro rfl ?_

theorem rotaryLoop (h : Setup k d) (hr : r < rows k) (hl : l < 64)
    (hi : i + tiles k r < 2^28)
    (cont : Walk (env k d th) n 3194 m ((3227,p%2)::(3228,i+tiles k r)::base k l) q) :
    Walk (env k d th) (n + 110*tiles k r) 3084 m (loop k l r p i 0)
      ((List.range (tiles k r)).foldr (Tree.rotaryTile k th.1 r l p i) q) := by
  suffices go : ∀ len t : Nat, t+len = tiles k r →
      Walk (env k d th) (n + 110*len) (if t = tiles k r then 3194 else 3084) m
        (if t = tiles k r then (3227,p%2)::(3228,i+tiles k r)::base k l else loop k l r p i t)
        ((List.range' t len).foldr (Tree.rotaryTile k th.1 r l p i) q) by
    have h₀ : 0 ≠ tiles k r := by have := two_le_tiles k r; omega
    simpa only [ite_eq_right h₀,List.range_eq_range'] using go (tiles k r) 0 (Nat.zero_add _)
  intro len
  induction len with
  | zero =>
    intro t ht
    rw [Nat.add_zero] at ht
    subst t
    rw [ite_eq_left rfl,ite_eq_left rfl]
    exact cont
  | succ len ih =>
    intro t ht
    have lt : t < tiles k r := by omega
    rw [ite_eq_right lt.ne,ite_eq_right lt.ne,List.range'_succ,List.foldr_cons,
      show n+110*(len+1) = n+110*len+6+104 by omega]
    exact rotaryTile h hr lt hl (by omega) (nextTile h hr lt hl hi (ih (t+1) (by omega)))

end Lachesis.SparseAttention.Walk
