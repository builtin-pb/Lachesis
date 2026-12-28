import Kernels.FA4SplitContext.CorrDivide

/-! # Parameter 12 and the four cumulative-length reads -/
namespace Lachesis.FA4SplitContext.Corr.Fix
open Front Flow Prepare Tile
variable {L : Type} {e : Env Nat L} {n m x tid b q h s : Nat} {tail : List (Entry L)}
  {M : Buffer → Nat → List L} {A : Nat → List L}
  {c : FA4SplitContext.Call} {p f a : Launched}
  (text : OfText e forward.line 5309 0) (H : Host c p f a) (G : Layout e c M A)

def scaleBank (c : FA4SplitContext.Call) (tid x b q h s : Nat) : Regs :=
  [(3154,0),(3153,0x3e47c895),(3152,0),(3151,1),(3150,tid/32%4+7),(3149,tid/32%4+3)] ++
    assigned c tid x b q h s

def lengthRegs (c : FA4SplitContext.Call) (tid x b q h s : Nat) : Regs :=
  (3163,c.nk b)::(3161,c.nq b)::(3157,c.q b)::scaleBank c tid x b q h s

def sizes (M : Buffer → Nat → List L) (c : FA4SplitContext.Call) (b : Nat) :=
  [read 3514 (M .cuQ b) (c.q b),read 3516 (M .cuK b) (c.k b),
   read 3517 (M .cuQ (b+1)) (c.q (b+1)),read 3519 (M .cuK (b+1)) (c.k (b+1))]

include text in
set_option maxRecDepth 8192 in
theorem configure
    (scale : e.bytes (.sp .param) 4 4 (2^18*13) = some (A 12))
    (next : Walk e n 3512 m (scaleBank c tid x b q h s) tail) :
    Walk e (n+7) 3505 m (assigned c tid x b q h s) (read 3510 (A 12) 0x3e47c895 :: tail) := by
  refine Go.alu (w:=tid/32%4) text rfl rfl rfl rfl rfl (a_low (k:=2) rfl (by decide)) ?_
  refine Go.alu (w:=tid/32%4+3) text rfl rfl rfl rfl rfl (by rw [a_add]; omega) ?_
  refine Go.alu (w:=tid/32%4+7) text rfl rfl rfl rfl rfl (by rw [a_add]; omega) ?_
  refine Go.alu (w:=1) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (w:=0) text rfl rfl rfl rfl rfl rfl ?_
  refine get text rfl rfl rfl scale (by decide) ?_
  refine Go.alu (w:=0) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel ?_ next
  repeat' first | exact True.intro | refine And.intro rfl ?_

theorem afterWord {regs : Regs} {j i base : Nat}
    (addr : regs.lookup j = some (base+4*i))
    (fit : base+4*(i+1) < 2^64) :
    opd 0 regs (.disp j 64 4) = some (base+4*(i+1)) := by
  rw [opd,addr]
  change some (ofInt 64 (↑(base+4*i)+(4:Int))) = _
  rw [show (↑(base+4*i)+(4:Int)) = ↑(base+4*(i+1)) by omega,ofInt_nat fit]

include text H G in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1200000 in
theorem lengths (hb : b < c.batch)
    (prefixK : ∀ i ≤ c.batch, e.bytes (.sp .global) 4 4 (c.base .cuK+4*i) = some (M .cuK i) ∧
      c.base .cuK+4*i < 2^64)
    (next : Walk e n 3521 m (lengthRegs c tid x b q h s) tail) :
    Walk e (n+9) 3512 m (scaleBank c tid x b q h s) (sizes M c b ++ tail) := by
  have l := H.batch_le
  have q₁ := G.data .cuQ (by simp) b (by change _ ≤ 4*(c.batch+1); omega)
  have q₂ := G.data .cuQ (by simp) (b+1) (by change _ ≤ 4*(c.batch+1); omega)
  have k₁ := prefixK b hb.le
  have k₂ := prefixK (b+1) hb
  have inc := H.lengths.2.2 b hb
  have maxq := (H.prefix_mono hb le_rfl).1.trans H.queries_le
  have maxk := (H.prefix_mono hb le_rfl).2.trans H.selection.2.2.2.2
  change c.q (b+1) ≤ 1024 at maxq
  change c.k (b+1) ≤ 65536 at maxk
  simp only [sizes,List.cons_append,List.nil_append]
  refine Go.alu (w:=4*b) text rfl rfl rfl rfl rfl
    ((mulWide32 _ (by omega : b < 2^31) (by decide : 4 < 2^31)).trans (Nat.mul_comm _ _)) ?_
  refine Go.alu (w:=c.base .cuQ + 4*b) text rfl rfl rfl rfl rfl
    ((a_add ..).trans (Nat.mod_eq_of_lt q₁.2)) ?_
  refine get text rfl rfl (disp rfl q₁.2) q₁.1 (by omega) ?_
  refine Go.alu (w:=c.base .cuK + 4*b) text rfl rfl rfl rfl rfl
    ((a_add ..).trans (Nat.mod_eq_of_lt k₁.2)) ?_
  refine get text rfl rfl (disp rfl k₁.2) k₁.1 (by omega) ?_
  refine get text rfl rfl (afterWord rfl q₂.2) q₂.1 (by omega) ?_
  refine Go.alu (w:=c.nq b) text rfl rfl rfl rfl rfl (a_sub_nat inc.1.le (by omega)) ?_
  refine get text rfl rfl (afterWord rfl k₂.2) k₂.1 (by omega) ?_
  refine Go.alu (w:=c.nk b) text rfl rfl rfl rfl rfl (a_sub_nat inc.2.le (by omega)) ?_
  refine Go.sel ?_ next
  repeat' first | exact True.intro | refine And.intro rfl ?_

end Lachesis.FA4SplitContext.Corr.Fix

#print axioms Lachesis.FA4SplitContext.Corr.Fix.lengths
