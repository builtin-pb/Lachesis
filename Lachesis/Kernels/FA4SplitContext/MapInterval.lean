import Kernels.FA4SplitContext.MapChange
import Kernels.FA4SplitContext.CorrInterval

/-! # The loader and the correctors select the same nonempty interval -/
namespace Lachesis.FA4SplitContext.Tile.Loader
open Front Flow Prepare
variable {L : Type} {e : Env Nat L} {n m : Nat} {tail : List (Entry L)}
  {c : FA4SplitContext.Call} {p f a : Launched} {tid x b pair h s prev i j flag : Nat}
  (text : OfText e forward.line 5309 0) (H : Host c p f a)
include text H

def startKeys (c : FA4SplitContext.Call) (tid x b pair h s prev i j flag : Nat) : Regs :=
  (885,c.n b)::(875,c.q b + pair*256)::lengths c tid x b pair h s prev i j flag

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1600000 in
theorem block_count (hb : b < c.batch) (hp : pair < c.pairs b)
    (next : Walk e n 1027 m (startKeys c tid x b pair h s prev i j flag) tail) :
    Walk e (n+13) 1014 m (lengths c tid x b pair h s prev i j flag) tail := by
  have len : c.nk b < 2^31 := (H.nk_bounds hb).2.trans_lt (by decide)
  have bound := (H.prefix_mono hb le_rfl).2.trans H.selection.2.2.2.2
  have q := (H.prefix_mono hb.le le_rfl).1.trans H.queries_le
  have pair_lt := hp.trans_le (H.pairs_bounds hb).2
  refine Go.alu (w:=c.nk b) text rfl rfl rfl rfl rfl (a_sub_nat (H.lengths.2.2 b hb).2.le
    (by change c.k (b+1) ≤ 65536 at bound; omega)) ?_
  refine Go.alu (w:=pair*256) text rfl rfl rfl rfl rfl (by rw [a_shl (P:=256) rfl,Nat.mod_eq_of_lt (by omega)]) ?_
  refine Go.alu (w:=c.q b+pair*256) text rfl rfl rfl rfl rfl
    (by rw [a_add]; change c.q b ≤ 1024 at q; omega) ?_
  iterate 9 refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (w:=c.n b) text rfl rfl rfl rfl rfl
    (GatedDelta.ceil_count (p:=6) len (.inl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl).2.2.2 ?_
  refine Go.sel ?_ next
  repeat' first | exact True.intro | refine And.intro rfl ?_

def interval (c : FA4SplitContext.Call) (tid x b pair h s prev i j flag : Nat) : Regs :=
  let w := c.width b (c.count b)
  let lo := s*w
  let hi := min (lo+w) (c.n b)
  (895,hi)::(893,lo)::startKeys c tid x b pair h s prev i j flag

set_option maxHeartbeats 1950000 in
set_option maxRecDepth 16384 in
theorem has_blocks (hb : b < c.batch) (hs : s < c.count b)
    (next : Walk e n 1039 m (interval c tid x b pair h s prev i j flag) tail) :
    Walk e (n+12) 1027 m (startKeys c tid x b pair h s prev i j flag) tail := by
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
  refine Go.past text rfl rfl rfl rfl ?_
  refine Go.sel ?_ next
  repeat' first | exact True.intro | refine And.intro rfl ?_

end Lachesis.FA4SplitContext.Tile.Loader
#print axioms Lachesis.FA4SplitContext.Tile.Loader.has_blocks
