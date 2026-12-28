import Kernels.FA4SplitContext.CombineLse
import Kernels.FA4SplitContext.CombineOutput

/-! # The final output guard

Every rejected row and head has a negative head in r21 by C266.
At C627 the sign is checked again after the whole accumulation loop.
-/

namespace Lachesis.FA4SplitContext.Combine.Control
open Front Flow Prepare

def OutFits (c : Call) (s : State) : Prop :=
  ∃ r h u, r < c.queries ∧ h < 16 ∧ s.regs 498 = some (destination c u r h)

def Gate (c : Call) (r h : Nat) : Prop :=
  0 ≤ toInt 32 h → r < c.queries ∧ h%2^32 < 16

def finalRegs (c : Call) (r h u : Nat) : Regs :=
  [(11,128),(12,2048),(15,c.base .out),(194,r),(192,0),(209,4*(u%32)),(207,h)]

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 12000 in
theorem last {L : Type} {e : Env Reg L} {W : Nat} {c : Call}
    (T : Text e 564 W)
    (addr : ∀ r < c.queries, ∀ h < 16, ∀ u, destination c u r h < 2^64)
    (r h u : Nat) (gate : Gate c r h) :
    Proves e 564 (OutFits c) 220 (finalRegs c r h u) := by
  refine skip (hi:=556) (ds:=[11,12,15,194,192,209,207]) T rfl (by decide +kernel) ?_
  refine alu (ns:=[h,0]) (v:=ind (toInt 32 h < 0)) T (by decide) rfl rfl rfl rfl ?_ ?_
  · rw [a_lts]; rfl
  refine branch (v:=ind (toInt 32 h < 0)) T (by decide) rfl rfl (by decide)
    (fun _ => bypass T (by decide) (by decide)) ?_
  intro no
  rw [ind_eq] at no
  obtain ⟨hr,hh⟩ := gate (by omega)
  have fit := addr r hr _ hh u
  let col := 4*(u%32)
  let a := r*2048+col
  let z := 128*(h%2^32)+a
  have eq : destination c u r (h%2^32) = c.base .out + z*2 := by
    unfold destination Call.vector z a col
    rw [Nat.zero_mul,Nat.zero_add]
    omega
  rw [eq] at fit
  refine alu (ns:=[h]) (v:=h%2^32) T (by decide) rfl rfl rfl rfl ?_ ?_
  · rw [a_cvt]; omega
  refine alu (ns:=[0,col]) (v:=col) T (by decide) rfl rfl rfl rfl ?_ ?_
  · rw [a_add,Nat.zero_add,Nat.mod_eq_of_lt (by unfold col; omega)]
  refine alu (ns:=[r,2048,col]) (v:=a) T (by decide) rfl rfl rfl rfl ?_ ?_
  · rw [a_mad,Nat.mod_eq_of_lt (by unfold z a at fit; omega)]
  refine alu (ns:=[128,h%2^32,a]) (v:=z) T (by decide) rfl rfl rfl rfl ?_ ?_
  · rw [a_mad,Nat.mod_eq_of_lt (by unfold z at fit; omega)]
  refine alu (ns:=[z,1]) (v:=z*2) T (by decide) rfl rfl rfl rfl ?_ ?_
  · rw [a_shl (P:=2) (by decide),Nat.mod_eq_of_lt (by omega)]
  refine alu (ns:=[c.base .out,z*2]) (v:=c.base .out+z*2) T (by decide) rfl rfl rfl rfl
    ((a_add ..).trans (Nat.mod_eq_of_lt fit)) ?_
  refine at_store T rfl rfl rfl ?_
  intro s kn
  refine ⟨_,_,u,hr,hh,?_⟩
  rw [eq]
  exact kn rfl

end Lachesis.FA4SplitContext.Combine.Control
