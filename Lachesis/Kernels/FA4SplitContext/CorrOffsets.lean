import Kernels.FA4SplitContext.CorrSlab

/-! # Forming the Tensor Memory address from the warp in the group -/
namespace Lachesis.FA4SplitContext.Corr.Fix
open Front Flow Prepare Tile

set_option maxHeartbeats 500000 in
theorem rowMask {tid : Nat} (lt : tid < 512) :
    (AluOp.and 32).apply [(AluOp.shl 32).apply [tid,16],6291456] = 2^16 * (32 * (tid/32%4)) := by
  have eq : ∀ i : Fin 512,
      (AluOp.and 32).apply [(AluOp.shl 32).apply [i.val,16],6291456] = 2^16 * (32 * (i.val/32%4)) := by
    decide +kernel
  exact eq ⟨tid,lt⟩

theorem offset {tid j : Nat} (ok : j < 2^16) :
    (AluOp.or 32).apply [2^16 * (32 * (tid/32%4)),j] = tensorAddr tid j := by
  change (2^16 * (32 * (tid/32%4)) ||| j) % 2^32 = _
  rw [← Nat.two_pow_add_eq_or_of_lt ok]
  unfold tensorAddr
  exact Nat.mod_eq_of_lt (by omega)

variable {L : Type} {e : Env Nat L} {n m tid f : Nat} {tail : List (Entry L)}
  {b : Regs} (text : OfText e forward.line 5309 0)

include text in
set_option maxHeartbeats 1300000 in
set_option maxRecDepth 16384 in
theorem setup_sweep (u : Nat) (stage : u = 0 ∨ u = 1) (lt : tid < 512)
    (low : Below 3203 b) (line : b.lookup 3191 = some tid)
    (next : Walk e n (3580+232*u) m (active tid u f b) tail) :
    Walk e (n+10) (3570+232*u) m ((3203+402*u,f)::b) tail := by
  rcases stage with rfl|rfl
  all_goals
    refine Go.alu (ns:=[tid,16]) text rfl rfl (by rw [vals,opd,List.lookup_cons]; simp only [show (3191 == 3203 + 402*0) = false by decide,show (3191 == 3203 + 402*1) = false by decide,line]; try rfl) rfl rfl rfl ?_
    refine Go.alu (w:=2^16 * (32 * (tid/32%4))) text rfl rfl rfl rfl rfl (rowMask lt) ?_
    iterate 8 refine Go.alu text rfl rfl rfl rfl rfl (offset (tid:=tid) (by decide)) ?_
    refine trimMany 11 low rfl rfl ?_ next
    repeat' first | exact True.intro | refine And.intro rfl ?_

end Lachesis.FA4SplitContext.Corr.Fix

#print axioms Lachesis.FA4SplitContext.Corr.Fix.setup_sweep
