import Kernels.SparseAttention.MaskRoleTile
import Kernels.SparseAttention.CancelReaders
import Kernels.SparseAttention.PrologueDefs

/-! # The mask producers from dispatch through the final failed request

The row ordinal advances once per reply. The tile count advances by
the number of stages used by the row, including its padding. -/

namespace Lachesis.SparseAttention
open Front Flow
variable {k : KLaunch} {d : KDecoded} {t : Thread k}

namespace Tree

def maskRows (t : Thread k) : Nat → Nat → Nat → List Nat → Tree
  | _, _, _, [] => exit
  | r, p, a, raw::rest =>
    length k r <|
      maskTiles t r (response t.1 p (257+ln t) raw <|
        maskRows t ((clcAnswer k.clusters raw).bind id |>.getD 0) (p+1) (a+tiles k r) rest)
        a 0 (tiles k r)

def maskRole (t : Thread k) (xs : List Nat) : Tree :=
  param k 72 8 <| param k 24 4 <| param k 56 8 <| param k 96 4 <| param k 4 4 <|
    maskRows t t.1 0 0 xs

end Tree

namespace Walk
open MaskRole
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option pp.maxSteps 300
variable {n m r p a : Nat} {q : Tree}

private theorem beginMask (h : Setup k d) (hr : r < rows k) (hl : ln t < 8)
    (cont : Walk (env k d t) n 2853 m (tile k (ln t) p a r 0) q) :
    Walk (env k d t) (n+15) 2838 m (row k (ln t) p a r) (Tree.length k r q) := by
  have T := h.ofText t
  have area := h.area .len
  simp only [Arr.size] at area
  have len : Arr.len.addr k + 4*r < 2^64 := by omega
  have nz : AluOp.apply (.setp .eq 64 false) [Arr.len.addr k,0] = 0 := by
    rw [a_eq,Nat.mod_eq_of_lt (by omega : Arr.len.addr k < 2^64)]
    exact ind_zero h.host.lengths
  refine Go.alu T rfl rfl rfl rfl rfl nz ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.past T rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (h.len_offset hr) ?_
  refine Go.alu T rfl rfl rfl rfl rfl ((a_add ..).trans (Nat.mod_eq_of_lt len)) ?_
  refine length h hr rfl rfl ?_ ?_
  · change some (ofInt 64 (((Arr.len.addr k + 4*r : Nat) : Int) + 0)) = _
    rw [add_zero,ofInt_nat len]
  refine Go.alu T rfl rfl rfl rfl rfl (h.add63 hr) ?_
  refine Go.alu T rfl rfl rfl rfl rfl (h.len_sign hr) ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := 0) rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (h.len_add hr) ?_
  refine Go.alu T rfl rfl rfl rfl rfl (h.len_shr hr) ?_
  refine Go.alu T rfl rfl rfl rfl rfl (h.len_max hr) ?_
  refine Go.alu T rfl rfl rfl rfl rfl (h.ids_offset hr) ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := 2048*r+8*ln t) (by rw [a_add]; have := h.rows_lt; omega) ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := 0) rfl ?_
  refine Go.sel ?_ cont
  repeat' first | refine And.intro rfl ?_ | exact True.intro

theorem maskRows (h : Setup k d) {xs : List Nat} (jobs : Jobs k r xs)
    (hr : r < rows k) (hl : ln t < 8) (bound : a+32*xs.length < 2^28) :
    Walk (env k d t) (3200*xs.length) 2838 m (row k (ln t) p a r) (Tree.maskRows t r p a xs) := by
  induction jobs generalizing a p with
  | @stop r raw _ ans =>
    have ht := h.tiles_le hr
    rw [List.length_singleton] at bound
    rw [Tree.maskRows,ans,List.length_singleton]
    refine Go.mono (n := 2+18+94*tiles k r+15) ?_ (by omega)
    refine beginMask h hr hl (maskTiles h hr hl (zero_add _) (by unfold tiles; omega) (by omega) ?_)
    exact responseMask h ans (low rfl) (exit h rfl rfl)
  | @next r raw j rest _ ans valid _ ih =>
    have ht := h.tiles_le hr
    rw [List.length_cons] at bound
    rw [Tree.maskRows,ans,List.length_cons]
    refine Go.mono (n := 3200*rest.length+18+94*tiles k r+15) ?_ (by omega)
    refine beginMask h hr hl (maskTiles h hr hl (zero_add _) (by unfold tiles; omega) (by omega) ?_)
    refine responseMask h ans (low rfl) ?_
    exact ih (a := a+tiles k r) (p := p+1) valid (by omega)

theorem maskStart (h : Setup k d) {xs : List Nat} (jobs : Jobs k t.1 xs) (hl : ln t < 8)
    (bound : 32*xs.length < 2^28) :
    Walk (env k d t) (3200*xs.length+10) 2829 m (common t) (Tree.maskRole t xs) := by
  have T := h.ofText t
  have offset : AluOp.apply (.mulWide 32 false) [ln t,8] = 8*ln t := by
    rw [a_wide (by omega) (by decide),Nat.mul_comm]
  refine Go.alu T rfl rfl rfl rfl rfl (w := t.1) rfl ?_
  refine param h (o := 72) rfl rfl rfl (by decide) ?_
  refine param h (o := 24) rfl rfl rfl (by decide) ?_
  refine param h (o := 56) rfl rfl rfl (by decide) ?_
  refine param h (o := 96) rfl rfl rfl (by decide) ?_
  rw [h.host.strides.2]
  refine param h (o := 4) rfl rfl rfl (by decide) ?_
  refine Go.alu T rfl rfl rfl rfl rfl offset ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := 0) rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := 0) rfl ?_
  refine Go.mono (Go.sel ?_ (maskRows (p := 0) (a := 0) h jobs (h.cta t) hl (by omega))) (by omega)
  repeat' first | refine And.intro rfl ?_ | exact True.intro

end Walk
end Lachesis.SparseAttention

#print axioms Lachesis.SparseAttention.Walk.maskStart
