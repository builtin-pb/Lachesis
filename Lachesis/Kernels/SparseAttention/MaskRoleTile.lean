import Kernels.SparseAttention.MaskRoleEmit

/-! # Warp 9, lanes 0–7, for one row -/

namespace Lachesis.SparseAttention
open Front Flow
variable {k : KLaunch} {d : KDecoded} {t : Thread k}

def Tree.maskTiles (t : Thread k) (r : Nat) (q : Tree) : Nat → Nat → Nat → Tree
  | _, _, 0 => q
  | a, i, s+1 =>
    pairs k r (64*i+8*ln t) <| emitMask t a r i <| maskTiles t r q (a+1) (i+1) s

namespace Walk
open MaskRole
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option pp.maxSteps 300
variable {n m p a r i s : Nat} {q : Tree}

private theorem maskRead (h : Setup k d) (hr : r < rows k) (hl : ln t < 8) (hi : i < tiles k r)
    (cont : Walk (env k d t) n 2860 m
      (put ((3029,64*i)::(3028,8*ln t)::tile k (ln t) p a r i) [3034,3035,3036,3037]
        (fun j => slot k r (64*i+8*ln t + 2*j) + 2^32 * slot k r (64*i+8*ln t + 2*j+1))) q) :
    Walk (env k d t) (n+7) 2853 m (tile k (ln t) p a r i)
      (Tree.pairs k r (64*i+8*ln t) q) := by
  have T := h.ofText t
  have ht := h.tiles_le hr
  have area := h.area .ids
  simp only [Arr.size] at area
  let j := 64*i+8*ln t
  have hj : j+8 ≤ 2048 := by unfold j; omega
  have ha : Arr.ids.addr k + 4*(2048*r+j) < 2^64 := by omega
  refine Go.alu T rfl rfl rfl rfl rfl (w := 8*ln t) (by rw [a_cvt]; omega) ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := 64*i) (by rw [a_shl (P := 64) rfl]; omega) ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := 64*i) (by rw [a_cvt]; omega) ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := 2048*r+j) (by rw [a_add]; unfold j; omega) ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := 4*(2048*r+j)) (by rw [a_shl (P := 4) rfl]; omega) ?_
  refine Go.alu T rfl rfl rfl rfl rfl ((a_add ..).trans (Nat.mod_eq_of_lt ha)) ?_
  refine pairs h hr hj (by omega) rfl rfl ?_ (Go.sel ?_ cont)
  · change some (ofInt 64 (((Arr.ids.addr k + 4*(2048*r+j) : Nat) : Int) + 0)) = _
    rw [add_zero, ofInt_nat ha]
  repeat' first | refine And.intro rfl ?_ | exact True.intro

theorem maskTiles (h : Setup k d) (hr : r < rows k) (hl : ln t < 8)
    (hs : i+s = tiles k r) (hpos : 0 < s) (ha : a+s < 2^28)
    (cont : Walk (env k d t) n 2947 m ((3013,p%2)::saved k (ln t) (a+s)) q) :
    Walk (env k d t) (n+94*s) 2853 m (tile k (ln t) p a r i) (Tree.maskTiles t r q a i s) := by
  induction s generalizing a i with
  | zero => omega
  | succ s ih =>
    have hi : i < tiles k r := by omega
    have hb : a < 2^28 := by omega
    rw [Tree.maskTiles]
    refine Go.mono (n := n+94*s+4+16+67+7) ?_ (by omega)
    refine maskRead h hr hl hi (assembleMask h hr hl hi (emitMask h hl hb (maskNext h hr hi hb ?_ ?_)))
    · intro more
      apply ih (by omega) (by omega) (by omega)
      rw [show a+1+s = a+(s+1) by omega]
      exact cont
    · intro done
      have : s = 0 := by omega
      subst s
      exact cont

end Walk
end Lachesis.SparseAttention
