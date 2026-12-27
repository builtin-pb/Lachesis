import Kernels.SparseAttention.MmaScore
import Kernels.SparseAttention.MmaProduct

/-! # Staggered products

Turn j starts QK for tile j and finishes PV for tile j−1.
The first turn omits PV, the drain turn omits QK. -/

namespace Lachesis.SparseAttention
open Front Flow SparseAttention.Mma

namespace Tree

def scores (c p i j : Nat) (q : Tree) : Tree :=
  wait c 229544 i <| fence .tcAfter <| wait c 229536 (i+1) <| fence (.proxy (.sp .shared)) <|
    fence (.thread .release .cta) <| fence .tcAfter <|
    qk c 0 0 <| qk c 0 1 <| commit c 229456 i <|
    (if j = 0 then wait c 229416 (p+1) else id) <| keys c (i%3) (i/3) q

def products (c i j : Nat) (q : Tree) : Tree :=
  if j = 0 then q else valuesTile c ((i-1)%3) (i-1) (j != 1) q

end Tree

namespace Walk
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n m p i j N : Nat} {q : Tree}

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

theorem scores (h : Setup k d) (hi : i < 2^32) (hj : j < 2^32)
    (cont : Walk (env k d t) n 2743 m (turn k p i j N) q) :
    Walk (env k d t) (n+142) 2601 m (turn k p i j N) (Tree.scores t.1 p i j q) := by
  have T := h.ofText t
  have tail : Walk (env k d t) (n+112) 2631 m (turn k p i j N) (Tree.keys t.1 (i%3) (i/3) q) := by
    refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu T rfl rfl rfl rfl rfl (div3 hi) ?_
    refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu T rfl rfl rfl rfl rfl (mod3 hi) ?_
    refine Go.sel ?_ (keys h (Nat.mod_lt i (by decide)) cont)
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  refine Go.alu T rfl rfl rfl rfl rfl (a_low (k := 1) (y := 1) rfl (by decide)) ?_
  refine Go.alu T rfl rfl rfl rfl rfl (flip_phase i) ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine wait h rfl rfl rfl rfl rfl (by decide) (by rw [response_phase]; simp [Nat.add_assoc]) ?_
  refine fence h rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine wait h rfl rfl rfl rfl rfl (by decide) (response_phase i) ?_
  refine fence h rfl rfl ?_
  refine fence h rfl rfl ?_
  refine fence h rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine qk h rfl rfl (by decide) (by decide) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine qk h rfl rfl (by decide) (by decide) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine commit h rfl rfl rfl (by decide) ?_
  refine Go.alu T rfl rfl rfl rfl rfl (a_ne j 0) ?_
  by_cases hz : j = 0
  · rw [ite_eq_left hz]
    refine Go.past T rfl rfl rfl (by simp [hz,ind]) ?_
    refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
    refine wait h rfl rfl rfl rfl rfl (by decide) (response_phase p) ?_
    exact Go.sel (b' := turn k p i j N) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩ tail
  · rw [ite_eq_right hz]
    refine Go.taken T rfl rfl rfl (by rw [ind_ne]; omega) ?_
    refine Go.sel ?_ (tail.mono (by omega))
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem products (h : Setup k d) (hi : i < 2^32) (hj : j < 2^32) (hji : j ≤ i)
    (cont : Walk (env k d t) n 2804 m (turn k p i j N) q) :
    Walk (env k d t) (n+61) 2743 m (turn k p i j N) (Tree.products t.1 i j q) := by
  have T := h.ofText t
  refine Go.alu T rfl rfl rfl rfl rfl (a_eq j 0) ?_
  unfold Tree.products
  split
  · next hz =>
    refine Go.taken T rfl rfl rfl (by simp [hz]) ?_
    refine Go.sel ?_ (cont.mono (by omega))
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  next hz =>
    have hi' : i-1 < 2^32 := by omega
    refine Go.past T rfl rfl rfl (by unfold ind; split <;> omega) ?_
    refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu T rfl rfl rfl rfl rfl (w := i-1) (by rw [a_add]; omega) ?_
    refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu T rfl rfl rfl rfl rfl (div3 hi') ?_
    refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu T rfl rfl rfl rfl rfl (mod3 hi') ?_
    refine Go.alu T rfl rfl rfl rfl rfl (w := (i-1)%2) (by rw [previous hi]; omega) ?_
    refine Go.sel ?_ (valuesTile h (s := (i-1)%3) (e := i-1) (by omega) hj cont)
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end Walk
end Lachesis.SparseAttention
