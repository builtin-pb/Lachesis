import Kernels.FA4SplitContext.CorrLengths

/-! # Actual key blocks in the correction pass
The upper bound is clamped, the lower is not. In every selected split
the interval contains at least one block. -/
namespace Lachesis.FA4SplitContext.Corr.Fix
open Front Flow Prepare Tile
variable {L : Type} {e : Env Nat L} {n m x tid b q h s : Nat} {tail : List (Entry L)}
  {c : FA4SplitContext.Call} {p f a : Launched}
  (text : OfText e forward.line 5309 0) (H : Host c p f a)
include text H

set_option maxHeartbeats 1100000 in
set_option maxRecDepth 16384 in
theorem blocks (hb : b < c.batch)
    (next : Walk e n 3531 m ((3173,c.n b)::lengthRegs c tid x b q h s) tail) :
    Walk e (n+10) 3521 m (lengthRegs c tid x b q h s) tail := by
  have len : c.nk b < 2^31 := (H.nk_bounds hb).2.trans_lt (by decide)
  refine Go.any (ns:=[c.nk b,31]) text rfl rfl rfl rfl (gives rfl) fun u0 h0 => ?_
  refine Go.any (ns:=[u0,26]) text rfl rfl rfl rfl (gives rfl) fun u1 h1 => ?_
  refine Go.any (ns:=[c.nk b,u1]) text rfl rfl rfl rfl (gives rfl) fun u2 h2 => ?_
  refine Go.any (ns:=[u2,6]) text rfl rfl rfl rfl (gives rfl) fun u3 h3 => ?_
  refine Go.any (ns:=[u2,4294967232]) text rfl rfl rfl rfl (gives rfl) fun u4 h4 => ?_
  refine Go.any (ns:=[c.nk b,u4]) text rfl rfl rfl rfl (gives rfl) fun u5 h5 => ?_
  refine Go.any (ns:=[c.nk b,4294967295]) text rfl rfl rfl rfl (gives rfl) fun u6 h6 => ?_
  refine Go.any (ns:=[u6,u5]) text rfl rfl rfl rfl (gives rfl) fun u7 h7 => ?_
  refine Go.any (ns:=[1,0,u7]) text rfl rfl rfl rfl (gives rfl) fun u8 h8 => ?_
  refine Go.any (ns:=[u3,u8]) text rfl rfl rfl rfl (gives rfl) fun u9 h9 => ?_
  rw [gives_apply] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 <;> try rfl
  have eq : u9 = c.n b := (GatedDelta.ceil_count (p:=6) len (.inl rfl) h0 h1 h2 h3 h4 h5 h6 h7 h8 h9).2.2.2
  rw [eq]
  refine Go.sel ?_ next
  repeat' first | exact True.intro | refine And.intro rfl ?_

def interval (c : FA4SplitContext.Call) (tid x b q h s : Nat) : Regs :=
  let lo := s * c.width b (c.count b)
  let hi := min (lo + c.width b (c.count b)) (c.n b)
  (3183,hi)::(3181,lo)::(3175,s)::lengthRegs c tid x b q h s

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 16384 in
theorem has_blocks (hb : b < c.batch) (hs : s < c.count b)
    (next : Walk e n 3549 m (interval c tid x b q h s) tail) :
    Walk e (n+18) 3531 m ((3173,c.n b)::lengthRegs c tid x b q h s) tail := by
  let d := c.count b
  let z := 2^16*d+s
  have dp : 0 < d := (H.count_bounds b).1
  have dm : d ≤ 9 := (H.count_bounds b).2.trans H.splits_bounds.2
  have valid : s < d := hs
  refine Go.any (ns:=[z,16]) text rfl rfl rfl rfl (gives rfl) fun a e1 => ?_
  have active : 0 < a ∧ a < 2^31 := by
    rw [gives_apply rfl] at e1
    have fit : z < 2^31 := by unfold z; omega
    rw [GatedDelta.sar_nat fit (by decide)] at e1
    unfold z at e1
    omega
  refine Go.any (ns:=[z,65535]) text rfl rfl rfl rfl (gives rfl) fun t e2 => ?_
  refine Go.any (ns:=[a,c.n b]) text rfl rfl rfl rfl (gives rfl) fun u e3 => ?_
  refine Go.any (ns:=[u,4294967295]) text rfl rfl rfl rfl (gives rfl) fun v e4 => ?_
  refine Go.any (ns:=[v,a]) text rfl rfl rfl rfl (gives (div_ok (by omega))) fun y e5 => ?_
  refine Go.any (ns:=[c.n b,0]) text rfl rfl rfl rfl (gives rfl) fun live e6 => ?_
  refine Go.any (ns:=[y,0,live]) text rfl rfl rfl rfl (gives rfl) fun width e7 => ?_
  refine Go.any (ns:=[width,t]) text rfl rfl rfl rfl (gives rfl) fun lo e8 => ?_
  refine Go.any (ns:=[lo,width]) text rfl rfl rfl rfl (gives rfl) fun bound e9 => ?_
  refine Go.any (ns:=[bound,c.n b]) text rfl rfl rfl rfl (gives rfl) fun hi e10 => ?_
  refine Go.any (ns:=[lo,hi]) text rfl rfl rfl rfl (gives rfl) fun empty e11 => ?_
  rw [gives_apply (div_ok (by omega))] at e5
  rw [gives_apply] at e1 e2 e3 e4 e6 e7 e8 e9 e10 e11 <;> try rfl
  obtain ⟨_,rfl,rfl,rfl,rfl,rfl⟩ := H.block_interval hb hs (z:=z) rfl
    e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11
  refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
  refine Go.past text rfl rfl rfl rfl ?_
  refine Go.sel ?_ next
  repeat' first | exact True.intro | refine And.intro rfl ?_

end Lachesis.FA4SplitContext.Corr.Fix

#print axioms Lachesis.FA4SplitContext.Corr.Fix.has_blocks
