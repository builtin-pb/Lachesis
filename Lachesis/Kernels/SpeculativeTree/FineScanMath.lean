import Kernels.SpeculativeTree.FineTree
import Proofs.Kit.Flow.Arith

/-! # Which pairs of lanes contribute to the scan

The half-warp shuffle on the downward pass swaps each pair's endpoints.
The non-endpoints keep their incoming values, even when the adder has
overflowed on an unused pair. -/

namespace Lachesis.SpeculativeTree.Fine
open Flow

def upSrc (k l : Nat) := (shflSrc .up l (2^k) 0).1%32
def dnSrc (k l : Nat) := (shflSrc .bfly l (2^(4-k)) 31).1%32

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

private theorem peers : ∀ l < 32, ∀ k < 5,
    ((l+1)%(2*2^k) = 0 → upSrc k l = l-2^k) ∧
    ((l+1)%(2*2^(4-k)) = 0 → dnSrc k l = l-2^(4-k)) ∧
    ((l+1)%(2*2^(4-k)) = 2^(4-k) → dnSrc k l = l+2^(4-k)) := by
  decide +kernel

theorem idx31 : ∀ l < 32, shflSrc .idx l 4294967295 31 = (31,true) := by
  decide +kernel

variable {f : Nat → Nat} {k l : Nat}

theorem selUp (hf : ∀ i, f i ≤ 0x7f800000) (hl : l < 32) (hk : k < 5) :
    AluOp.selp.apply [fp .add (up f k l) (up f k (upSrc k l)),
      up f k l,ind ((l+1)%(2*2^k) = 0)] = up f (k+1) l := by
  rw [a_sel_ind,up]
  split
  · rename_i h
    rw [(peers l hl k hk).1 h]
    exact (Chunk.sum_word (up_le hf _ _) (up_le hf _ _)).2.1
  · rfl

theorem selFirst (hf : ∀ i, f i ≤ 0x7f800000) (hl : l < 32) :
    AluOp.selp.apply [up f 0 l, fp .add (up f 0 l) (up f 0 (upSrc 0 l)),
      ind (l%2 = 0)] = up f 1 l := by
  rw [←selUp hf hl (by decide : 0 < 5),a_sel_ind,a_sel_ind]
  split <;> split <;> first | rfl | omega

theorem selRoot (f : Nat → Nat) (l : Nat) :
    AluOp.selp.apply [0,up f 5 l,ind (l = 31)] = down f 0 l := by
  rw [a_sel_ind,down]

def pair (f : Nat → Nat) (k l : Nat) :=
  if (l+1)%(2*2^(4-k)) = 0 then fp .add (down f k l) (down f k (dnSrc k l))
  else down f k l

theorem selPair (f : Nat → Nat) (k l : Nat) :
    AluOp.selp.apply [fp .add (down f k l) (down f k (dnSrc k l)),down f k l,
      ind ((l+1)%(2*2^(4-k)) = 0)] = pair f k l := a_sel_ind ..

theorem selDown (hl : l < 32) (hk : k < 5) :
    AluOp.selp.apply [down f k (dnSrc k l),pair f k l,
      ind ((l+1)%(2*2^(4-k)) = 2^(4-k))] = down f (k+1) l := by
  rw [a_sel_ind,down,pair]
  dsimp only
  split
  · rename_i h
    have hn : 2^(4-k) ≠ (0:Nat) := by positivity
    rw [h,ite_eq_right hn,(peers l hl k hk).2.2 h]
  · split
    · rename_i h
      rw [(peers l hl k hk).2.1 h]
    · rfl

theorem selLast (hl : l < 32) :
    AluOp.selp.apply [down f 4 (dnSrc 4 l),fp .add (down f 4 l) (down f 4 (dnSrc 4 l)),
      ind (l%2 = 0)] = down f 5 l := by
  rw [←selDown hl (by decide : 4 < 5),a_sel_ind,a_sel_ind,pair]
  split <;> split <;> first | rfl | omega | (split <;> first | rfl | omega)

theorem setEq {a b : Nat} (ha : a < 2^32) (hb : b < 2^32) :
    (AluOp.setp .eq 32 false).apply [a,b] = ind (a = b) := by
  rw [a_eq,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb]

end Lachesis.SpeculativeTree.Fine
