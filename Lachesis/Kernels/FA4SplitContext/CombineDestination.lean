import Kernels.FA4SplitContext.CombineColumns

/-! # The high-column guard at C184–190

The branch directly to C189 brings a false p94. Only the other arm, and
only a zero value of r252 on that arm, reaches the stores.
-/

namespace Lachesis.FA4SplitContext.Combine.Control
open Front Flow

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 12000 in
theorem destination_ok {L : Type} {e : Env Reg L} {W : Nat} {c : Call}
    (T : Text e 564 W) (small : c.queries ≤ 1024)
    (addr : ∀ r < c.queries, ∀ h < 16, ∀ u, destination c u r h < 2^64)
    (t q : Nat) : Proves e 564 (OutFits c) 19 (CScan.loaded c t q) := by
  refine sel (b':=destRegs c) ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩ ?_
  refine skip (hi:=113) (ds:=[11,12,13,14,15]) T rfl (by decide +kernel) ?_
  refine alu (ns:=[0]) (v:=0) T (by decide) rfl rfl rfl rfl rfl ?_
  refine skip (hi:=116) (ds:=[117,11,12,13,14,15]) T rfl (by decide +kernel) ?_
  refine split_path T (by decide) rfl (by decide) ?_ ?_
  · refine alu (ns:=[0]) (v:=1) T (by decide) rfl rfl rfl rfl rfl ?_
    refine branch (v:=1) T (by decide) rfl rfl (by decide)
      (fun _ => bypass T (by decide) (by decide)) ?_
    intro no
    cases no
  refine sel (b':=destRegs c) ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩ ?_
  refine skip (hi:=140) (ds:=[11,12,13,14,15]) T rfl (by decide +kernel) ?_
  refine use (d:=119) (by decide +kernel) ?_
  intro x
  let ok := x%2^32 = 0
  refine alu (ns:=[x,0]) (v:=ind ok) T (by decide) rfl rfl rfl rfl ?_ ?_
  · rw [a_eq]; rfl
  refine skip (hi:=144) (ds:=[117,119,11,12,13,14,15]) T rfl (by decide +kernel) ?_
  refine alu (ns:=[ind ok]) (v:=ind (¬ok)) T (by decide) rfl rfl rfl rfl ?_ ?_
  · by_cases good : ok <;> simp [ind,good] <;> rfl
  refine branch (v:=ind (¬ok)) T (by decide) rfl rfl (by decide)
    (fun _ => bypass T (by decide) (by decide)) ?_
  intro no
  rw [ind_eq,not_not] at no
  refine sel ?_ (columns T small addr x no)
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end Lachesis.FA4SplitContext.Combine.Control

#print axioms Lachesis.FA4SplitContext.Combine.Control.destination_ok
