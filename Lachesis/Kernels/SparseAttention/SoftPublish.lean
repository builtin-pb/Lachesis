import Kernels.SparseAttention.SoftStart
import Kernels.SparseAttention.Remember
import Kernels.SparseAttention.Box

/-! # The P handoff

A lane stores four 16-byte strips. The halves go to adjacent banks
of 32 keys. Before reusing this single buffer, the lane waits for
the commit for the previous tile, which can be in any of the three
KV stages. No such wait is needed for the first tile of a row. -/

namespace Lachesis.SparseAttention
open Front Flow
variable {k : KLaunch} {d : KDecoded} {t : Thread k}

def Soft.prob (t : Thread k) (a : Nat) :=
  Layout.p (t.2.val%64) (32*(wp t/2)+8*a) 0

def Soft.pairReg (l : Nat) := if l = 15 then 680 else 558+8*l

namespace Tree

def previousPV (c i j : Nat) (q : Tree) : Tree :=
  if j = 0 then q else wait c (229464+8*((i-1)%3)) ((i-1)/3+1) q

def publishP (t : Thread k) (f : Nat → Nat) (q : Tree) : Tree :=
  fence (.proxy (.sp .shared)) <| (List.range 4).foldr (fun a =>
    store 4 ((List.range 4).map fun u => smBytesAt t.1 (Soft.prob t a+u*4) 4)
      ((List.range 4).map fun u => f (4*a+u))) q

end Tree

namespace Walk
open Soft
variable {n pc m i j : Nat} {b : Regs} {q : Tree}

set_option maxRecDepth 4096
set_option maxHeartbeats 800000

private theorem beforePV (h : Setup k d) (hi : 0 < i ∧ i < 2^28)
    (old : b.lookup 120 = some i) (live : ∀ x v, b.lookup x = some v → x < 682)
    (cont : Walk (env k d t) n 669 m b q) :
    Walk (env k d t) (n+12) 657 m b
      (Tree.wait t.1 (229464+8*((i-1)%3)) ((i-1)/3+1) q) := by
  have T := h.ofText t
  have sm : i-1 < 2^32 := by omega
  refine Go.alu T rfl rfl (ns := [i,4294967295]) (by simp [vals,opd,old]) rfl rfl
    (w := i-1) (by rw [a_add]; omega) ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (div3 sm) ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (mod3 sm) ?_
  refine Go.alu T rfl rfl rfl rfl rfl (a_low (y := 1) (k := 1) rfl (by decide)) ?_
  iterate 3 refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := adr (229464+8*((i-1)%3)))
    (by rcases Mma.stages (Nat.mod_lt (i-1) (show 0 < 3 by decide)) with e|e|e <;> rw [e] <;> rfl) ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine wait h rfl rfl ?_ rfl rfl (by unfold smBytes; omega) (response_phase _) ?_
  · change some (ofInt 32 (((adr (229464+8*((i-1)%3))) : Int)+0)) = _
    rw [add_zero,ofInt_nat (by unfold adr; omega)]
  exact carry (keep := []) 12 cont live rfl rfl trivial

theorem previousPV (h : Setup k d) (hi : i < 2^28) (hj : j ≤ i)
    (step : b.lookup 116 = some j) (old : b.lookup 120 = some i)
    (live : ∀ x v, b.lookup x = some v → x < 682)
    (cont : Walk (env k d t) n 669 m b q) :
    Walk (env k d t) (n+14) 655 m b (Tree.previousPV t.1 i j q) := by
  have T := h.ofText t
  refine Go.alu T rfl rfl (ns := [j,0]) (by simp [vals,opd,step]) rfl rfl (a_eq j 0) ?_
  unfold Tree.previousPV
  split
  · refine Go.taken T rfl rfl rfl (by rw [ind_ne]; omega) ?_
    exact carry (keep := []) 1 (cont.mono (by omega)) live rfl rfl trivial
  · refine Go.past T rfl rfl rfl (by unfold ind; split <;> omega) ?_
    exact carry (keep := []) 1 (beforePV h (by omega) old live cont) live rfl rfl trivial

private theorem stripP (h : Setup k d) (hw : wp t < 4) {f : Nat → Nat} (a : Nat) (ha : a < 4)
    (hp : Nat.blt pc Site.length = true)
    (hc : line pc = (none, .st .weak (.sp .shared) 4 (.disp 100 32 (221184+1024*(a : Int)))
      ((List.range 4).map fun u => .reg (pairReg (4*a+u)))))
    (addr : b.lookup 100 = some (pAddr t))
    (src : ∀ l < 16, b.lookup (pairReg l) = some (f l))
    (cont : Walk (env k d t) n (pc+1) m b q) :
    Walk (env k d t) (n+1) pc m b
      (Tree.store 4 ((List.range 4).map fun u => smBytesAt t.1 (prob t a+u*4) 4)
        ((List.range 4).map fun u => f (4*a+u)) q) := by
  have hb : prob t a + 16 ≤ smBytes := by unfold prob Layout.p smBytes; omega
  have al : prob t a % 16 = 0 := by unfold prob Layout.p; omega
  refine store h (a := adr (prob t a)) hp hc ?_ ?_ ?_ cont
  · rw [opd,addr]
    change some (ofInt 32 ((pAddr t : Int)+(221184+1024*(a : Int)))) = _
    exact congrArg some (ofInt_add (by unfold pAddr adr prob Layout.p wp ln; omega)
      (by unfold adr; unfold smBytes at hb; omega))
  · have p0 := src (4*a) (by omega)
    have p1 := src (4*a+1) (by omega)
    have p2 := src (4*a+2) (by omega)
    have p3 := src (4*a+3) (by omega)
    simp [show List.range 4 = [0,1,2,3] from rfl,vals,opd,p0,p1,p2,p3]
  · rw [List.length_map,List.length_range]
    have hx := h.own t (.inl rfl) (show prob t a < smBytes by omega) al (by decide)
    simp only [Env.elems,hx,Option.isSome_some,guard,↓reduceIte,Option.bind_eq_bind]
    refine mapM_all fun u hu => mapM_all fun y hy => ?_
    rw [List.mem_range] at hu hy
    rw [show adr (prob t a)+u*4+y = adr (prob t a+u*4+y) by unfold adr; omega]
    exact h.own t (al := 1) (.inl rfl) (by omega) (Nat.mod_one _) (by decide)

theorem publishP (h : Setup k d) (hw : wp t < 4) {f : Nat → Nat}
    (addr : b.lookup 100 = some (pAddr t))
    (src : ∀ l < 16, b.lookup (pairReg l) = some (f l))
    (cont : Walk (env k d t) n 674 m b q) :
    Walk (env k d t) (n+5) 669 m b (Tree.publishP t f q) := by
  refine fence h rfl rfl ?_
  refine stripP h hw 0 (by decide) rfl rfl addr src ?_
  refine stripP h hw 1 (by decide) rfl rfl addr src ?_
  refine stripP h hw 2 (by decide) rfl rfl addr src ?_
  exact stripP h hw 3 (by decide) rfl rfl addr src cont

end Walk
end Lachesis.SparseAttention
