import Kernels.SparseAttention.GatherRead
import Kernels.SparseAttention.GatherPay
import Kernels.SparseAttention.GatherWait

/-! # The issuer's inner loop, PCs 2189–2395

The private counter advances once per tile. Its quotient and remainder
name the phase and ring stage of both gather halves.
-/

namespace Lachesis.SparseAttention
open Front Flow

def Tree.gTile (k : KLaunch) (c r p I u j : Nat) (q : Tree) : Tree :=
  let i := I+j
  gRead k r j u (gFree c p j
    (wait c (229464+8*(i%3)) (i/3) (gPay k c r j (i%3) u (i/3) q)))

namespace Walk
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n m u r p I j : Nat} {q : Tree}

set_option maxRecDepth 4096
set_option maxHeartbeats 800000
set_option pp.maxSteps 240

theorem gTile (h : Setup k d) (hu : u < 4) (hr : r < rows k)
    (hi : I+tiles k r < 2^28) (hj : j < tiles k r)
    (cont : Walk (env k d t) n (if j+1 = tiles k r then 2396 else 2189) m
      (Gather.loop k u r p I (j+1)) q) :
    Walk (env k d t) (n+190) 2189 m (Gather.loop k u r p I j) (Tree.gTile k t.1 r p I u j q) := by
  have ht := h.ofText t
  have hn := h.tiles_le hr
  have hj' : j < 32 := by omega
  refine gRead h hu hr hj' (gFree h hj' (gStage h (by omega) (gPay h hu hj' ?_)))
  have flat : AluOp.apply (.add 32) [I+j,1] = I+(j+1) := by rw [a_add]; omega
  have local' : AluOp.apply (.add 32) [j,1] = j+1 := by rw [a_add,Nat.mod_eq_of_lt (by omega)]
  refine Go.alu ht rfl rfl rfl rfl rfl flat ?_
  refine Go.alu ht rfl rfl rfl rfl rfl local' ?_
  refine Go.alu ht rfl rfl rfl rfl rfl (a_ne _ _) ?_
  refine Go.bra ht rfl rfl rfl ?_ ?_
  · intro more
    have := ind_ne.mp more
    rw [ite_eq_right (by omega : j+1 ≠ tiles k r)] at cont
    refine Go.sel ?_ cont
    repeat' first | refine And.intro rfl ?_ | exact True.intro
  intro last
  have := ind_eq.mp last
  rw [ite_eq_left (by omega : j+1 = tiles k r)] at cont
  refine Go.sel ?_ cont
  repeat' first | refine And.intro rfl ?_ | exact True.intro

theorem gLoop (h : Setup k d) (hu : u < 4) (hr : r < rows k)
    (hi : I+tiles k r < 2^28)
    (cont : Walk (env k d t) n 2396 m (Gather.loop k u r p I (tiles k r)) q) :
    Walk (env k d t) (n + 190*tiles k r) 2189 m (Gather.loop k u r p I 0)
      ((List.range (tiles k r)).foldr (Tree.gTile k t.1 r p I u) q) := by
  suffices go : ∀ l j : Nat, j+l = tiles k r →
      Walk (env k d t) (n + 190*l) (if j = tiles k r then 2396 else 2189) m
        (Gather.loop k u r p I j) ((List.range' j l).foldr (Tree.gTile k t.1 r p I u) q) by
    have h0 : 0 ≠ tiles k r := by have := two_le_tiles k r; omega
    simpa only [ite_eq_right h0,List.range_eq_range'] using go (tiles k r) 0 (Nat.zero_add _)
  intro l
  induction l with
  | zero =>
    intro j hj
    rw [Nat.add_zero] at hj
    subst j
    rw [ite_eq_left rfl]; exact cont
  | succ l ih =>
    intro j hj
    have lt : j < tiles k r := by omega
    rw [ite_eq_right lt.ne,List.range'_succ,List.foldr_cons,
      show n+190*(l+1) = n+190*l+190 by omega]
    exact gTile h hu hr hi lt (ih (j+1) (by omega))

end Walk
end Lachesis.SparseAttention
#print axioms Lachesis.SparseAttention.Walk.gLoop
