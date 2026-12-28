import Kernels.FA4SplitContext.CombineRule
import Kernels.FA4SplitContext.CombineReduction

/-! # The log-store guard for arbitrary replies

The four signed comparisons at C362–C368 reject negative and out-of-range
rows and heads. Their raw register values may be wider than their operands.
-/

namespace Lachesis.FA4SplitContext.Combine.Control
open Front Flow Prepare

def LseFits (c : Call) (s : State) : Prop :=
  ∃ r h, r < c.queries ∧ h < 16 ∧ s.regs 310 = some (c.base .lse + 4*c.logIndex r h 0)

private theorem or_ind (a b : Prop) [Decidable a] [Decidable b] :
    (AluOp.or 1).apply [ind a,ind b] = ind (a ∨ b) := by
  by_cases ha : a <;> by_cases hb : b <;> simp [ind,ha,hb] <;> rfl

theorem small64 (x : Nat) (hx : x ≤ 1024) : toInt 64 x = x := by
  unfold toInt
  rw [Nat.mod_eq_of_lt (by omega),if_pos (by omega)]

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 12000 in
theorem lse {L : Type} {e : Env Reg L} {W : Nat} {c : Call}
    (T : Text e 322 W) (small : c.queries ≤ 1024)
    (addr : ∀ r < c.queries, ∀ h < 16, c.base .lse + 4*c.logIndex r h 0 < 2^64)
    (t q : Nat) : Proves e 322 (LseFits c) 19 (CScan.loaded c t q) := by
  refine sel (b':=[(16,c.queries),(17,c.queries),(18,16),(19,c.base .lse)]) ?_ ?_
  · exact ⟨rfl,rfl,rfl,rfl,trivial⟩
  refine skip (hi:=309) (ds:=[16,17,18,19]) T rfl (by decide +kernel) ?_
  refine use (d:=187) (by decide +kernel) ?_
  intro h
  refine use (d:=194) (by decide +kernel) ?_
  intro r
  let negR := toInt 64 r < 0
  let negH := toInt 32 h < 0
  let badR := (c.queries : Int) ≤ toInt 64 r
  let badH := 16 ≤ toInt 32 h
  refine alu (ns:=[r,0]) (v:=ind negR) T (by decide) rfl rfl rfl rfl ?_ ?_
  · rw [a_lts]; rfl
  refine alu (ns:=[c.queries]) (v:=c.queries) T (by decide) rfl rfl rfl rfl (cvt_s (by omega)) ?_
  refine alu (ns:=[r,c.queries]) (v:=ind badR) T (by decide) rfl rfl rfl rfl ?_ ?_
  · rw [a_ges,small64 _ small]
  refine alu (ns:=[h,0]) (v:=ind negH) T (by decide) rfl rfl rfl rfl ?_ ?_
  · rw [a_lts]; rfl
  refine alu (ns:=[ind negR,ind negH]) T (by decide) rfl rfl rfl rfl (or_ind ..) ?_
  refine alu (ns:=[ind (negR ∨ negH),ind badR]) T (by decide) rfl rfl rfl rfl (or_ind ..) ?_
  refine alu (ns:=[h,16]) (v:=ind badH) T (by decide) rfl rfl rfl rfl ?_ ?_
  · rw [a_ges]; rfl
  refine alu (ns:=[ind badH,ind ((negR ∨ negH) ∨ badR)]) T (by decide) rfl rfl rfl rfl (or_ind ..) ?_
  refine branch (v:=ind (badH ∨ (negR ∨ negH) ∨ badR)) T (by decide) rfl rfl (by decide)
    (fun _ => bypass T (by decide) (by decide)) ?_
  intro no
  rw [ind_eq] at no
  have valid : r%2^64 < c.queries ∧ h%2^32 < 16 := by
    unfold badH badR negR negH toInt at no
    split_ifs at no <;> omega
  have fit := addr _ valid.1 _ valid.2
  let z := c.queries*(h%2^32)+r%2^64
  have eq : 4*c.logIndex (r%2^64) (h%2^32) 0 = z*4 := by
    unfold Call.logIndex z
    rw [Nat.mul_zero,Nat.zero_add,Nat.mul_comm (h%2^32),Nat.mul_comm 4]
  rw [eq] at fit
  refine alu (ns:=[h]) (v:=h%2^32) T (by decide) rfl rfl rfl rfl ?_ ?_
  · rw [a_cvt]; omega
  refine alu (ns:=[c.queries,h%2^32,r]) (v:=z) T (by decide) rfl rfl rfl rfl ?_ ?_
  · rw [a_mad,Nat.add_mod,Nat.mod_eq_of_lt (show c.queries*(h%2^32) < 2^64 by unfold z at fit; omega)]
    exact Nat.mod_eq_of_lt (show z < 2^64 by omega)
  refine alu (ns:=[z,2]) (v:=z*4) T (by decide) rfl rfl rfl rfl ?_ ?_
  · rw [a_shl (P:=4) (by decide),Nat.mod_eq_of_lt (by omega)]
  refine alu (ns:=[c.base .lse,z*4]) (v:=c.base .lse+z*4) T (by decide) rfl rfl rfl rfl
    ((a_add ..).trans (Nat.mod_eq_of_lt fit)) ?_
  refine at_store T rfl rfl rfl ?_
  intro s kn
  refine ⟨_,_,valid.1,valid.2,?_⟩
  rw [eq]
  exact kn rfl

end Lachesis.FA4SplitContext.Combine.Control
