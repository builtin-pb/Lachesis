import Kernels.AllReduce.Entry
import Kernels.AllReduce.Ring.Layout
import Proofs.Kit.Flow.Arith

/-! # The push through the grid wait and release

Here x is the row, y the block within the row, u the thread in that block. The width in the launch parameter equals the seven blocks' 896 eight-element columns. Every thread of the first block goes through the release. -/

namespace Lachesis.AllReduce.Push
open Front Lachesis.Flow

variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread} {n x y u i : Nat}
    {T : Track (S.prog.env t) (Follows (S := S) t.1)}

def atGrid (n x y u : Nat) : Regs :=
  [(1,128),(4,7),(5,n),(6,262144),(7,y),(8,128),(9,u),(10,128*y+u),(11,x),
    (12,8*(128*y+u)),(13,7168),(14,7168*x),(15,x%8),(16,x/8*8)]

def grid (κ : Fin S.launches.length) (i : Nat) : Actions :=
  [(i+7,argumentRead (S := S) κ 588 4 (.num 7168)), (i+11,⟨[[.asyncWait .grid]],[]⟩)]

set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

theorem to_grid (H : History S C) (h : OfText (S.prog.env t) text.line Site.pushEnd 0)
    (hx : x < 2048) (hy : y < 7) (hu : u < 128)
    (p : T.Walk i i 0 0 (initial [y,128,u,x,7,n]) []) :
    T.Walk i (i+12) 12 0 (atGrid n x y u) (grid (S := S) t.1 i) := by
  have p := p.alu (ns := [262144]) (w := 262144) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [y]) (w := y) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [128]) (w := 128) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [u]) (w := u) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [y,128,u]) (w := 128*y+u) h rfl rfl rfl rfl rfl
    (by rw [a_mad, Nat.mul_comm y, Nat.mod_eq_of_lt (by omega)])
  have p := p.alu (ns := [x]) (w := x) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [128*y+u,3]) (w := 8*(128*y+u)) h rfl rfl rfl rfl rfl
    (by rw [a_shl (P := 8) rfl, Nat.mod_eq_of_lt (by omega), Nat.mul_comm])
  have p := p.field (x := 13) (o := 588) (n := 4) H h rfl rfl rfl (.inl rfl)
    rfl (by decide) (H.contract.call t.1).shape.2
  have p := p.alu (ns := [7168,x]) (w := 7168*x) h rfl rfl rfl rfl rfl
    (by rw [a_mul,Nat.mod_eq_of_lt (by omega)])
  have p := p.alu (ns := [x,7]) (w := x%8) h rfl rfl rfl rfl rfl
    (a_low (k := 3) rfl (by decide))
  have p := p.alu (ns := [x,2147483640]) (w := x/8*8) h rfl rfl rfl rfl rfl
    (by rw [a_and (by rw [Calls.high_mask hx]; omega), Calls.high_mask hx])
  have p := p.one (out := ⟨[[.asyncWait .grid]],[]⟩) h (pc := Site.pushGrid) rfl rfl (fun _ _ => rfl)
  exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)



def afterFence (j x y : Nat) : Nat := if x = 0 ∧ y = 0 then j+4 else j+3
def release (j x y : Nat) : Actions :=
  if x = 0 ∧ y = 0 then [(j+3,⟨[[.fence (.thread .release .gpu)]],[]⟩)] else []

theorem publish {j : Nat} {rs : Actions} (h : OfText (S.prog.env t) text.line Site.pushEnd 0)
    (hx : x < 2048) (hy : y < 7)
    (p : T.Walk i j 12 0 (atGrid n x y u) rs) :
    T.Walk i (afterFence j x y) 16 0 (atGrid n x y u) (rs ++ release j x y) := by
  have lt : x ||| y < 2^32 := Nat.or_lt_two_pow (by omega) (by omega)
  have p := p.alu (ns := [x,y]) (w := x ||| y) h rfl rfl rfl rfl rfl (Nat.mod_eq_of_lt lt)
  have p := p.alu (ns := [x ||| y,0]) (w := ind (x ||| y ≠ 0)) h rfl rfl rfl rfl rfl
    (by rw [a_ne, Nat.mod_eq_of_lt lt]; rfl)
  have p := p.branch (w := ind (x ||| y ≠ 0)) h rfl rfl rfl
  unfold afterFence release
  split
  next yes =>
    rw [ite_eq_left (ind_zero (not_not.mpr (Nat.or_eq_zero_iff.mpr yes)))] at p
    have p := p.one (pc := Site.publish) (out := ⟨[[.fence (.thread .release .gpu)]],[]⟩)
      h rfl rfl (fun _ _ => rfl)
    exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)
  next no =>
    have nn : ind (x ||| y ≠ 0) ≠ 0 := ind_ne.mpr (fun h => no (Nat.or_eq_zero_iff.mp h))
    rw [ite_eq_right nn] at p
    rw [List.append_nil]
    exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)

end Lachesis.AllReduce.Push
