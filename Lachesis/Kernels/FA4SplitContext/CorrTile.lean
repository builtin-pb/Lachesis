import Kernels.FA4SplitContext.TileRegion

/-! # Four-float vectors in the shared FP32 epilogue tile
The low three bits of a row permute each group of eight vectors.
Both the scalar producer and the transposed consumer use this offset. -/
namespace Lachesis.FA4SplitContext.Corr.Fix
open Front Flow Tile

def pad (u r v : Nat) := 3072 + 65536*u + 16384*(v/8) + 128*r + 16*((r%8) ^^^ (v%8))
def vec (x u r v : Nat) := (List.range 4).map fun j => Tile.shared x (pad u r v+j*4) 4

theorem lowXor (x y : Nat) : (x%8 ^^^ y%8) < 8 :=
  show (x%8 ^^^ y%8) < 2^3 from Nat.xor_lt_two_pow (by omega) (by omega)

theorem pad_bound {u r v : Nat} (hu : u < 2) (hr : r < 128) (hv : v < 32) :
    pad u r v % 16 = 0 ∧ pad u r v + 16 ≤ 134144 := by
  have h := lowXor r v
  unfold pad
  omega

theorem pad_inj {u r v u' r' v' : Nat}
    (hr : r < 128) (hv : v < 32) (hr' : r' < 128) (hv' : v' < 32)
    (eq : pad u r v = pad u' r' v') : u = u' ∧ r = r' ∧ v = v' := by
  have h := lowXor r v
  have h' := lowXor r' v'
  unfold pad at eq
  have er : r = r' := by omega
  have ex : r%8 ^^^ v%8 = r%8 ^^^ v'%8 := by rw [er]; rw [er] at eq h; omega
  have em : v%8 = v'%8 := by
    have := congrArg (r%8 ^^^ ·) ex
    simpa [← Nat.xor_assoc] using this
  rw [er,em] at eq
  omega

variable {S : Launches} {p f a : Launched} {t : S.Thread} {c : FA4SplitContext.Call}
  (H : History c S p f a) (ht : t.1.val = 1)
include H ht

theorem store_vec {u r v : Nat} (hu : u < 2) (hr : r < 128) (hv : v < 32) :
    (S.prog.env t).elems (.sp .shared) 4 4 (1024+pad u r v) =
      some (vec t.2.1.val u r v) :=
  elements H ht (by decide) (pad_bound hu hr hv).1 (by decide)
    ((pad_bound hu hr hv).2.trans (by decide))

theorem load_vec {u r v : Nat} (hu : u < 2) (hr : r < 128) (hv : v < 32) :
    (S.prog.env t).elems (.sp .shared) 8 2 (1024+pad u r v) =
      some [Tile.shared t.2.1.val (pad u r v) 8,Tile.shared t.2.1.val (pad u r v+8) 8] :=
  elements H ht (k:=8) (n:=2) (off:=pad u r v) (by decide) (pad_bound hu hr hv).1
    (by decide) ((pad_bound hu hr hv).2.trans (by decide))

end Lachesis.FA4SplitContext.Corr.Fix

#print axioms Lachesis.FA4SplitContext.Corr.Fix.pad_inj
