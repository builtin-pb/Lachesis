import Kernels.SparseAttention.SoftTrace
import Kernels.SparseAttention.SoftTraceFinish
import Kernels.SparseAttention.SoftTraceVote

/-! # One witness per half of the 64 heads

Index the softmax lanes by tile, side and head. There is one accumulator
per feature, and each belongs to exactly one side. The raw reciprocal is
the multiplier only when the vote passes. -/

namespace Lachesis.SparseAttention.Soft
open Front

def assemble (part : Nat → Nat → Nat → Tile) (last : Nat → Nat → Ending)
    (acc : Nat → Nat → Nat → Nat) (out : Nat → Nat → Nat) : Row where
  lane j b h := (part j b h).lane
  acc := acc
  denominator b h := (last b h).den
  reciprocal b h := Output.factor (last b h).live (last b h).recip
  out := out
  lse h := (last 0 h).lse

/-- The QK and PV chains come from their respective readbacks. Each
moving input to PV comes from the same packed multiplication as its
neighboring feature. -/
structure Products (k : KLaunch) (d : KDecoded) (r g : Nat)
    (part : Nat → Nat → Nat → Tile) (last : Nat → Nat → Ending)
    (acc seed : Nat → Nat → Nat → Nat) (out : Nat → Nat → Nat) : Prop where
  qk : ∀ j < tiles k r, ∀ b < 2, ∀ h < 32, ∀ col < 64,
    Chain 18 (query k d r (32*g+h) ∘ feature b) (operand k d false r j col ∘ feature b) 0
      (if col/32 = b then (part j b h).own (col%32) else (part j b h).sent (col%32))
  first : ∀ h < 32, ∀ e < 512, seed 0 h e = 0
  keep : ∀ j < tiles k r, 0 < j → ∀ h < 32, ∀ e < 512,
    (part j (e/128%2) h).moves = false → seed j h e = acc (j-1) h e
  scale : ∀ j < tiles k r, 0 < j → ∀ b < 2, ∀ h < 32, (part j b h).moves = true →
    ∀ u < 8, ∃ x p, Scale.Multiplied x (part j b h).lane.factor p ∧
      ∀ e < 512, e/128%2 = b → (128*(e/256)+e%128)/32 = u →
        x (e%32) = acc (j-1) h e ∧ seed j h e = Scale.word p (e%32)
  pv : ∀ j < tiles k r, ∀ h < 32, ∀ e < 512,
    Chain 4 (fun l => rounded (part j (l/32) h).q (l%32))
      (fun l => operand k d false r j l e) (seed j h e) (acc j h e)
  output : ∀ b < 2, ∀ h < 32, ∀ e < 512, e/128%2 = b → ∃ y,
    G .mul [if (last b h).live then acc (tiles k r - 1) h e else 0,
      Output.factor (last b h).live (last b h).recip] y ∧ Half y (out h e)

/-- The remaining observations for a half of one row: the lane steps,
all offers to each vote, and what each lane saw of its peer. -/
structure Links (k : KLaunch) (d : KDecoded) (r g : Nat)
    (part : Nat → Nat → Nat → Tile) (last : Nat → Nat → Ending)
    (acc seed : Nat → Nat → Nat → Nat) (out : Nat → Nat → Nat) : Prop extends
    Products k d r g part last acc seed out where
  tile : ∀ j < tiles k r, ∀ b < 2, ∀ h < 32,
    (part j b h).mask = maskWord k r (64*j+32*b) ∧ (part j b h).Facts k
      (if j = 0 then negInf else (part (j-1) b h).lane.top)
      (if j = 0 then 0 else (part (j-1) b h).lane.total)
      (if j = 0 then 0xf149f2ca else (part (j-1) b h).lane.center)
  read : ∀ j < tiles k r, ∀ b < 2, ∀ h < 32, ∀ l < 8, ∀ u < 2,
    (part j b h).recv (2*l+u) = bits (quad (part j (1-b) h).sent l) (64*u) 64
  peak : ∀ j < tiles k r, ∀ b < 2, ∀ h < 32,
    (part j b h).otherPeak = (part j (1-b) h).lane.peak % 2^32
  move : ∀ j < tiles k r, ∀ b < 2, ∀ h < 32, ∃ v : Offers,
    (part j b h).moves = (voteOf .any v != 0) ∧ ∀ l : Fin 32,
      v l = some ⟨526,(cmp ⟨false,false,true,false⟩ (part j b l.val).lane.change 0x40c00000).toNat⟩
  finish : ∀ b < 2, ∀ h < 32, ∃ t : Thread k, wp t/2 = b ∧
    (last b h).Facts t (part (tiles k r - 1) b h).lane
  sum : ∀ b < 2, ∀ h < 32,
    (last b h).peerSum = (part (tiles k r - 1) (1-b) h).lane.sum % 2^32
  live : ∀ b < 2, ∀ h < 32, ∃ v : Offers,
    (last b h).live = (voteOf .any v != 0) ∧ ∀ l : Fin 32,
      v l = some ⟨1201,(cmp ⟨true,false,true,true⟩ (last b l.val).den 0).toNat⟩

end Lachesis.SparseAttention.Soft
