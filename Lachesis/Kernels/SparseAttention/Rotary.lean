import Kernels.SparseAttention.RotaryHead
import Kernels.SparseAttention.RotaryLoop

/-! # Both rotary warps from the dispatch through the final reply -/

namespace Lachesis.SparseAttention
open Front Flow

namespace Tree

def rotaryRows (k : KLaunch) (c l : Nat) : Nat → Nat → Nat → List Nat → Tree
  | _, _, _, [] => exit
  | r, p, i, raw::xs =>
    length k r <|
      (List.range (tiles k r)).foldr (rotaryTile k c r l p i) <|
        response c p (266+l) raw <|
          rotaryRows k c l ((clcAnswer k.clusters raw).bind id |>.getD 0) (p+1) (i+tiles k r) xs

def rotary {k : KLaunch} (t : Thread k) (xs : List Nat) :=
  rotaryStart k (rotaryRows k t.1 (t.2.val-320) t.1 0 0 xs)

end Tree

namespace Walk
open Rotary
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option pp.maxSteps 300
variable {k : KLaunch} {d : KDecoded} {th : Thread k} {q : Tree} {xs : List Nat}
  {n m r p i l : Nat}

private theorem beginRotary (h : Setup k d) (hr : r < rows k) (hl : l < 64)
    (cont : Walk (env k d th) n 3084 m (loop k l r p i 0) q) :
    Walk (env k d th) (n+20) 3064 m (row k l r p i) (Tree.length k r q) := by
  have T := h.ofText th
  have ha := h.area .len
  simp only [Arr.size] at ha
  have len : Arr.len.addr k + 4*r < 2^64 := by omega
  have nz : AluOp.apply (.setp .eq 64 false) [Arr.len.addr k,0] = 0 := by
    rw [a_eq,Nat.mod_eq_of_lt (by omega : Arr.len.addr k < 2^64)]
    exact ind_zero h.host.lengths
  have phase : AluOp.apply .selp [1,0,AluOp.apply (.setp .ne 32 false) [p%2,0]] = p%2 := by
    rcases Nat.mod_two_eq_zero_or_one p with hh|hh <;> rw [hh] <;> rfl
  have neg : ∀ j < 33, 0 < j → AluOp.apply (.neg 32) [j] = 2^32-j := by decide +kernel
  have room := h.area .ids
  simp only [Arr.size] at room
  have small := h.rows_lt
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
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (h.ids_offset hr) ?_
  refine Go.alu T rfl rfl rfl rfl rfl phase ?_
  refine Go.alu T rfl rfl rfl rfl rfl
    (neg _ (Nat.lt_succ_of_le (h.tiles_le hr)) (by have := two_le_tiles k r; omega)) ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := 2048*r+l/8) (by rw [a_add]; omega) ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := 4*(2048*r+l/8)) ?_ ?_
  · rw [a_shl (P := 4) rfl]; omega
  refine Go.alu T rfl rfl rfl rfl rfl (w := cursor k r l 0) ?_ ?_
  · rw [a_add]; unfold cursor Rotary.index; omega
  refine Go.alu T rfl rfl rfl rfl rfl (w := 0) rfl ?_
  refine Go.sel ?_ cont
  repeat' first | exact True.intro | refine And.intro rfl ?_

theorem rotaryRows (h : Setup k d) (jobs : Jobs k r xs) (hr : r < rows k)
    (hl : l < 64) (bound : i+32*xs.length < 2^28) :
    Walk (env k d th) (3600*xs.length) 3064 m (row k l r p i) (Tree.rotaryRows k th.1 l r p i xs) := by
  induction jobs generalizing i p with
  | @stop r raw _ ans =>
    have ht := h.tiles_le hr
    rw [List.length_singleton] at bound
    rw [Tree.rotaryRows,ans,List.length_singleton]
    refine Go.mono (n := 2+18+110*tiles k r+20) ?_ (by omega)
    refine beginRotary h hr hl (rotaryLoop h hr hl (by omega) ?_)
    exact responseRotary h ans (low rfl) (exit h rfl rfl)
  | @next r raw j rest _ ans valid _ ih =>
    have ht := h.tiles_le hr
    rw [List.length_cons] at bound
    rw [Tree.rotaryRows,ans,List.length_cons]
    refine Go.mono (n := 3600*rest.length+18+110*tiles k r+20) ?_ (by omega)
    refine beginRotary h hr hl (rotaryLoop h hr hl (by omega) ?_)
    refine responseRotary h ans (low rfl) ?_
    exact ih (i := i+tiles k r) (p := p+1) valid (by omega)

theorem rotary (h : Setup k d) (jobs : Jobs k th.1 xs)
    (ht : 320 ≤ th.2.val) (bound : 32*xs.length < 2^28) :
    Walk (env k d th) (3600*xs.length+66) 2998 m (common th) (Tree.rotary th xs) :=
  rotaryHead h ht (rotaryRows h jobs (h.cta th) (by have := h.thread th; omega) (by omega))

end Walk
end Lachesis.SparseAttention

#print axioms Lachesis.SparseAttention.Walk.rotary
