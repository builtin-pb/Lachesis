import Kernels.SpeculativeTree.FinePhaseFinish
import Kernels.SpeculativeTree.ChunkStorage
import Kernels.SpeculativeTree.Bar

/-! # Sources of the non-atomic shared loads at their barrier ordinals -/

namespace Lachesis.SpeculativeTree.Fine
open Front Exec
open FinalShared (bytes dynName scalarName planeName)
open CoarseStage (crossing plane best pref)
variable {S : Launches} {n : Nat} {calls : Nat → Batch}
  {H : History S programs n calls}

inductive Fetch (x : Batch) (t : S.Thread) (y : Nat) : Nat → List Location → Nat → Prop
  | copy {s c} (lead : t.2.2.val = 0) (hs : s < 3) (hc : c < x.chunks) :
      Fetch x t y 1 (bytes t (planeName s) (4*c)) (plane x t.2.1.val s c)
  | selected : Fetch x t y 2 (bytes t (scalarName 2) 0)
      ((crossing x t.2.1.val).getD (2^32-1))
  | scaled : Fetch x t y 2 (bytes t (scalarName 0) 0) y
  | aggregate {c} (hc : crossing x t.2.1.val = some c) :
      Fetch x t y 2 (bytes t (scalarName 1) 0) (pref x t.2.1.val c)
  | previous {c} (hc : crossing x t.2.1.val = some c) :
      Fetch x t y 2 (bytes t dynName 2052) (best x t.2.1.val c)
  | sum {c w} (hc : crossing x t.2.1.val = some c) (lead : t.2.2.val = 0)
      (lo : 0 < w) (hi : w < 32) :
      Fetch x t y 3 (bytes t dynName (32+4*w)) (warpSum x t.2.1.val c w)
  | total {c} (hc : crossing x t.2.1.val = some c) :
      Fetch x t y 4 (bytes t dynName 2060) (chunkSum (Chunk.weights x t.2.1.val) c)
  | warp {c} (hc : crossing x t.2.1.val = some c) (hu : t.2.2.val < 32) :
      Fetch x t y 5 (bytes t dynName (4*t.2.2.val)) (warps x t.2.1.val c t.2.2.val)
  | carry {c} (hc : crossing x t.2.1.val = some c) :
      Fetch x t y 6 (bytes t dynName (4*(t.2.2.val/32)))
        (down (warps x t.2.1.val c) 5 (t.2.2.val/32))
  | flag {c} (hc : crossing x t.2.1.val = some c) (hu : t.2.2.val ≠ 0) :
      Fetch x t y 7 (byte t (t.2.2.val-1)) (back x t.2.1.val c (t.2.2.val-1))
  | latest {c w} (hc : crossing x t.2.1.val = some c) (miss : index x t.2.1.val = x.vocab)
      (lead : t.2.2.val = 0) (lo : 0 < w) (hi : w < 32) :
      Fetch x t y 10 (bytes t dynName (32+4*w)) (warpLatest x t.2.1.val c w)
  | noCross (hc : crossing x t.2.1.val = none) :
      Fetch x t y 3 (bytes t dynName 2052) (fallback x t.2.1.val)
  | maximum {c} (hc : crossing x t.2.1.val = some c) (miss : index x t.2.1.val = x.vocab) :
      Fetch x t y 12 (bytes t dynName 2052) (fallback x t.2.1.val)

def Before (P : Plans H) (t : S.Thread) (phase : Nat) : Prop :=
  ∀ {u : S.Thread} (hu : u.1.val%3 = 2), u.1 = t.1 →
    ∀ ⦃e : H.E⦄ ⦃i k y⦄, H.X.ev e = .own u (u,i) k y → H.barIndex u i < phase →
      (H.barAt u i ∨ ∃ a : Access Location Empty .thread,
        y = .acc a ∧ a.op.writes ∧ Chunk.LocalByte a) → i < (P.atThread u hu).lane.cut

end Lachesis.SpeculativeTree.Fine
