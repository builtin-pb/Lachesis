import Kernels.FA4SplitContext.MatrixBank
import Kernels.FA4SplitContext.CorrCountdown

/-! # Two reads, the key-block count and the clamped split interval -/
namespace Lachesis.FA4SplitContext.Tile.Matrix
open Front Flow Prepare

def offsets {L} (c : FA4SplitContext.Call) (M : Buffer → Nat → List L) (b : Nat) :=
  [read 1583 (M .cuK b) (c.k b),read 1584 (M .cuK (b+1)) (c.k (b+1))]

variable {L : Type} {e : Env Reg L} {n m i k b s : Nat}
  {tail : List (Entry L)} {M : Buffer → Nat → List L}
  {c : FA4SplitContext.Call} {p f a : Launched}
  (text : OfText e forward.line 5309 0) (H : Host c p f a) (hb : b < c.batch)

include text H hb

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
theorem lengths
    (prefixK : ∀ i ≤ c.batch, e.bytes (.sp .global) 4 4 (c.base .cuK+4*i) = some (M .cuK i) ∧
      c.base .cuK+4*i < 2^64)
    (next : Walk e n 1596 m ((1377,c.n b)::startTile c b s i k) tail) :
    Walk e (n+15) 1581 m (startTile c b s i k) (offsets c M b ++ tail) := by
  have l := H.batch_le
  have k₁ := prefixK b hb.le
  have k₂ := prefixK (b+1) hb
  have inc := H.lengths.2.2 b hb
  have maxk := (H.prefix_mono hb le_rfl).2.trans H.selection.2.2.2.2
  change c.k (b+1) ≤ 65536 at maxk
  have len : c.nk b < 2^31 := (H.nk_bounds hb).2.trans_lt (by decide)
  simp only [offsets,List.cons_append,List.nil_append]
  refine Go.alu (w:=4*b) text rfl rfl rfl rfl rfl
    ((mulWide32 _ (by omega : b < 2^31) (by decide : 4 < 2^31)).trans (Nat.mul_comm _ _)) ?_
  refine Go.alu (w:=c.base .cuK + 4*b) text rfl rfl rfl rfl rfl
    ((a_add ..).trans (Nat.mod_eq_of_lt k₁.2)) ?_
  refine get text rfl rfl (disp rfl k₁.2) k₁.1 (by omega) ?_
  refine get text rfl rfl (Corr.Fix.afterWord rfl k₂.2) k₂.1 (by omega) ?_
  refine Go.alu (w:=c.nk b) text rfl rfl rfl rfl rfl (a_sub_nat inc.2.le (by omega)) ?_
  iterate 9 refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (w:=c.n b) text rfl rfl rfl rfl rfl
    (GatedDelta.ceil_count (p:=6) len (.inl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl).2.2.2 ?_
  refine Go.sel ?_ next
  repeat' first | exact True.intro | refine And.intro rfl ?_

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem interval (hs : s < c.count b)
    (next : ∀ lo hi, lo < hi → hi ≤ 1024 → Corr.Fix.turns c b s = hi-lo-1 →
      Walk e n 1608 m (first c.batch i k lo hi) tail) :
    Walk e (n+12) 1596 m ((1377,c.n b)::startTile c b s i k) tail := by
  let z := 2^16*c.count b+s
  have dp := (H.count_bounds b).1
  have dm := (H.count_bounds b).2.trans H.splits_bounds.2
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
  obtain ⟨_,_,_,_,_,lt,le,_⟩ := H.block_bounds hb hs
  refine Go.past text rfl rfl rfl rfl ?_
  refine Go.sel ?_ (next _ _ lt le rfl)
  repeat' first | exact True.intro | refine And.intro rfl ?_

end Lachesis.FA4SplitContext.Tile.Matrix
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.interval
