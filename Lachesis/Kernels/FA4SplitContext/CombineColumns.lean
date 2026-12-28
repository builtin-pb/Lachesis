import Kernels.FA4SplitContext.CombineGuarded

/-! # The two coordinates that precede the output guard

The row is the sum of two sign-extended words even for malformed loads.
The column keeps exactly bits 2–6. The high-column term is zero on every
path past C190.
-/

namespace Lachesis.FA4SplitContext.Combine.Control
open Front Flow

private theorem column (x : Nat) : ∃ u : Nat, x &&& 124 = 4*(u%32) := by
  have low : x &&& 124 = (x%128) &&& 124 := by
    calc x &&& 124 = x &&& ((2^7-1) &&& 124) := by rfl
         _ = (x%128) &&& 124 := by rw [← Nat.and_assoc,Nat.and_two_pow_sub_one_eq_mod]
  have check : ∀ y : Fin 128, y.val &&& 124 = 4*(y.val/4%32) := by decide +kernel
  exact ⟨x%128/4,low.trans (check ⟨_,Nat.mod_lt _ (by decide)⟩)⟩

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 12000 in
theorem columns {L : Type} {e : Env Reg L} {W : Nat} {c : Call}
    (T : Text e 564 W) (small : c.queries ≤ 1024)
    (addr : ∀ r < c.queries, ∀ h < 16, ∀ u, destination c u r h < 2^64)
    (x : Nat) (zero : x%2^32 = 0) :
    Proves e 564 (OutFits c) 146 ((119,x)::destRegs c) := by
  refine skip (hi:=151) (ds:=[119,11,12,13,14,15]) T rfl (by decide +kernel) ?_
  refine use (d:=148) (by decide +kernel) ?_
  intro a
  refine alu (ns:=[a]) (v:=sx a) T (by decide) rfl rfl rfl rfl rfl ?_
  refine skip (hi:=189) (ds:=[149,148,119,11,12,13,14,15]) T rfl (by decide +kernel) ?_
  refine use (d:=178) (by decide +kernel) ?_
  intro y
  obtain ⟨u,eq⟩ := column y
  refine alu (ns:=[y,124]) (v:=4*(u%32)) T (by decide) rfl rfl rfl rfl ?_ ?_
  · rw [a_and (by omega),eq]
  refine skip (hi:=200) (ds:=[179,178,149,148,119,11,12,13,14,15]) T rfl (by decide +kernel) ?_
  refine use (d:=189) (by decide +kernel) ?_
  intro b
  refine alu (ns:=[x,7]) (v:=0) T (by decide) rfl rfl rfl rfl ?_ ?_
  · rw [a_shl (P:=128) (by decide),Nat.mul_mod,zero,Nat.zero_mul,Nat.zero_mod]
  refine alu (ns:=[b]) (v:=sx b) T (by decide) rfl rfl rfl rfl rfl ?_
  refine alu (ns:=[0]) (v:=0) T (by decide) rfl rfl rfl rfl rfl ?_
  refine sel (b':=(192,0)::(191,sx b)::(149,sx a)::(179,4*(u%32))::destRegs c) ?_ ?_
  · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  refine skip (hi:=204) (ds:=[192,191,149,179,11,12,13,14,15]) T rfl (by decide +kernel) ?_
  let r := (sx b + sx a)%2^64
  refine alu (ns:=[sx b,sx a]) (v:=r) T (by decide) rfl rfl rfl rfl rfl ?_
  refine skip (hi:=210) (ds:=[194,192,191,149,179,11,12,13,14,15]) T rfl (by decide +kernel) ?_
  refine sel ?_ (guarded T small addr r u (Nat.mod_lt _ (by decide)) (row_bound a b))
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end Lachesis.FA4SplitContext.Combine.Control
