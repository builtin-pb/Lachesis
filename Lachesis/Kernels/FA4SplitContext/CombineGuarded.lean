import Kernels.FA4SplitContext.CombineLast

/-! # Selecting a legal head or the negative sentinel

The unsigned comparison at C259 removes the negative half of a sum of
two sign-extended 32-bit integers. C261 tests the positive bound as a
signed comparison. The fourth predicate need not itself be known.
-/

namespace Lachesis.FA4SplitContext.Combine.Control
open Front Flow

def destRegs (c : Call) : Regs :=
  [(11,128),(12,2048),(13,c.queries),(14,16),(15,c.base .out)]

def sx (x : Nat) := ofInt 64 (toInt 32 x)

private theorem signs (x : Nat) :
    sx x < 2^31 ∨ 2^64-2^31 ≤ sx x ∧ sx x < 2^64 := by
  unfold sx ofInt toInt
  split <;> omega

theorem row_bound (a b : Nat) :
    (sx b + sx a)%2^64 < 2^32 ∨ 0xfffffffeffffffff < (sx b + sx a)%2^64 := by
  have := signs a
  have := signs b
  omega

private theorem pass {h r : Nat} {c : Call}
    (bound : r < 2^32 ∨ 0xfffffffeffffffff < r)
    (hr : ¬0xfffffffeffffffff < r)
    (hq : ¬(c.queries : Int) ≤ toInt 64 r)
    (hh : ¬16 ≤ toInt 32 h)
    (pos : 0 ≤ toInt 32 h) : r < c.queries ∧ h%2^32 < 16 := by
  unfold toInt at hq hh pos
  split_ifs at hq hh pos <;> omega

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 12000 in
theorem guarded {L : Type} {e : Env Reg L} {W : Nat} {c : Call}
    (T : Text e 564 W) (small : c.queries ≤ 1024)
    (addr : ∀ r < c.queries, ∀ h < 16, ∀ u, destination c u r h < 2^64)
    (r u : Nat) (fit : r < 2^64) (bound : r < 2^32 ∨ 0xfffffffeffffffff < r) :
    Proves e 564 (OutFits c) 210 ((194,r)::(192,0)::(179,4*(u%32))::destRegs c) := by
  refine use (d:=187) (by decide +kernel) ?_
  intro h
  refine use (d:=199) (by decide +kernel) ?_
  intro p
  let neg := 0xfffffffeffffffff < r
  let row := (c.queries : Int) ≤ toInt 64 r
  let head := 16 ≤ toInt 32 h
  let k1 := if head then 0xffffffff else h
  let k2 := if row then 0xffffffff else k1
  let k3 := if neg then 0xffffffff else k2
  let k := if p = 0 then k3 else 0xffffffff
  have gate : Gate c r k := by
    intro pos
    unfold k k3 k2 k1 neg row head at pos ⊢
    split_ifs at pos ⊢ <;> first | exact pass bound (by assumption) (by assumption) (by assumption) pos
                                  | exact ((by decide : ¬0 ≤ toInt 32 0xffffffff) pos).elim
  refine alu (ns:=[r,0xfffffffeffffffff]) (v:=ind neg) T (by decide) rfl rfl rfl rfl ?_ ?_
  · rw [a_gtu,Nat.mod_eq_of_lt fit]; rfl
  refine alu (ns:=[c.queries]) (v:=c.queries) T (by decide) rfl rfl rfl rfl (cvt_s (by omega)) ?_
  refine alu (ns:=[r,c.queries]) (v:=ind row) T (by decide) rfl rfl rfl rfl ?_ ?_
  · rw [a_ges,small64 _ small]
  refine alu (ns:=[16,h]) (v:=ind head) T (by decide) rfl rfl rfl rfl ?_ ?_
  · simp [AluOp.apply,Cmp.on,Cmp.test,ind,head]; rfl
  refine alu (ns:=[0xffffffff,h,ind head]) (v:=k1) T (by decide) rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine alu (ns:=[0xffffffff,k1,ind row]) (v:=k2) T (by decide) rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine alu (ns:=[0xffffffff,k2,ind neg]) (v:=k3) T (by decide) rfl rfl rfl rfl (a_sel_ind ..) ?_
  refine alu (ns:=[0xffffffff,k3,p]) (v:=k) T (by decide) rfl rfl rfl rfl (a_sel ..) ?_
  refine skip (hi:=219) (ds:=[207,206,205,204,203,202,201,200,199,187,194,192,179,11,12,13,14,15])
    T rfl (by decide +kernel) ?_
  refine alu (ns:=[4*(u%32)]) (v:=4*(u%32)) T (by decide) rfl rfl rfl rfl ?_ ?_
  · rw [a_cvt]; omega
  refine sel ?_ (last T addr r k u gate)
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end Lachesis.FA4SplitContext.Combine.Control
