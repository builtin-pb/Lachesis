import Kernels.FA4SplitContext.MapBegin
import Kernels.FA4SplitContext.CorrLengths

/-! # A loader visits the chosen request -/
namespace Lachesis.FA4SplitContext.Tile.Loader
open Front Lachesis.Flow Prepare
variable {L : Type} {e : Env Nat L} {n m x tid b pair h s prev i j : Nat} {tail : List (Entry L)}
  {M : Buffer → Nat → List L} {A : Nat → List L}
  {c : FA4SplitContext.Call} {p f a : Launched}
  (text : OfText e forward.line 5309 0) (H : Host c p f a) (G : Layout e c M A)

def offsets (c : FA4SplitContext.Call) (M : Buffer → Nat → List L) (b : Nat) :=
  [read 983 (M .cuQ b) (c.q b), read 985 (M .cuK b) (c.k b),
    read 986 (M .cuK (b+1)) (c.k (b+1))]

def lengths (c : FA4SplitContext.Call) (tid x b pair h s prev i j : Nat) (flag : Nat := 0) :=
  (862,c.k (b+1))::(861,c.k b)::(859,c.q b)::(856,b)::
    startTile c tid x b pair h s prev i j flag

include text H G in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1500000 in
theorem load_lengths (hb : b < c.batch)
    (prefixK : ∀ i ≤ c.batch, e.bytes (.sp .global) 4 4 (c.base .cuK+4*i) = some (M .cuK i) ∧
      c.base .cuK+4*i < 2^64)
    (next : Walk e n 987 m (lengths c tid x b pair h s prev i j) tail) :
    Walk e (n+7) 980 m (startTile c tid x b pair h s prev i j) (offsets c M b ++ tail) := by
  have l := H.batch_le
  have q₁ := G.data .cuQ (by simp) b (by change _ ≤ 4*(c.batch+1); omega)
  have k₁ := prefixK b hb.le
  have k₂ := prefixK (b+1) hb
  have inc := H.lengths.2.2 b hb
  have maxq := (H.prefix_mono hb le_rfl).1.trans H.queries_le
  have maxk := (H.prefix_mono hb le_rfl).2.trans H.selection.2.2.2.2
  change c.q (b+1) ≤ 1024 at maxq
  change c.k (b+1) ≤ 65536 at maxk
  simp only [offsets,List.cons_append,List.nil_append]
  refine Go.alu (w:=b) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (w:=4*b) text rfl rfl rfl rfl rfl
    ((mulWide32 _ (by omega : b < 2^31) (by decide : 4 < 2^31)).trans (Nat.mul_comm _ _)) ?_
  refine Go.alu (w:=c.base .cuQ + 4*b) text rfl rfl rfl rfl rfl
    ((a_add ..).trans (Nat.mod_eq_of_lt q₁.2)) ?_
  refine get text rfl rfl (disp rfl q₁.2) q₁.1 (by omega) ?_
  refine Go.alu (w:=c.base .cuK + 4*b) text rfl rfl rfl rfl rfl
    ((a_add ..).trans (Nat.mod_eq_of_lt k₁.2)) ?_
  refine get text rfl rfl (disp rfl k₁.2) k₁.1 (by omega) ?_
  refine get text rfl rfl (Corr.Fix.afterWord rfl k₂.2) k₂.1 (by omega) ?_
  refine Go.sel ?_ next
  repeat' first | exact True.intro | refine And.intro rfl ?_

end Lachesis.FA4SplitContext.Tile.Loader
