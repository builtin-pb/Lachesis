import Kernels.FA4Backward.Main.LoadReadHost
import Kernels.FA4Backward.Main.LoadReadPacket

/-! # The TMA-backed operands of paired MMA, ready for `Mma.outs`

An issue consumes sixteen BF16s per row, from a single copy site
in the rank that owns that operand. Each theorem gives the selected
256-bit word and the bit extraction at every step of its dot product.
No assumption is made about finite inputs. -/

namespace Lachesis.Backward.Main.Load
open Front Setup Exec

set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
    {i j m n a b d h r : Nat} {f : Tile.Plane} {acc : Bool}
    {e q : H.E} {v : Val}

theorem shared_length {g : Nat → Nat → Nat → Nat} :
    (sharedFp t h n g).length = 32*n := by
  simp [sharedFp,List.length_flatMap,Nat.mul_comm]

private theorem fits {c : Call} {l : KLaunch} {x : Buffer} :
    input c l x b h i j < 2^16 := by
  unfold input
  split
  · decide
  exact Nat.mod_lt _ (by decide : 0 < 256^2)

variable (ht : Active D t) (hu : Active D u) (even : block t%2 = 0)
    (cta : block u = block t+h) (hh : h < 2) (hi : i < D.c.tiles)
    (hm : m < 8) (all : S.prog.Executes H.runs H.X)
    (cf : Confined D.c D.A.ℓ H.X)

include ht hu even cta hh hi hm all cf

theorem score_rows_packet (plane : f = .k ∨ f = .v)
    (read : H.X.ev e = .unit q ⟨(Product.score t (f.start 0) b d m).rows h,
      .read .weak (.feed .src) v⟩)
    (src : FromTile D H u f i (m/4) e) (hr : r < 128) :
    ∃ w, v.part 256 r = some w ∧ ∀ z < 16, bits w (16*z) 16 =
      input D.c D.A.ℓ f.buf (batch D t) (pack D t/2) (256*pairX D t + 128*h + r) (16*m+z) := by
  let values := fun r z => input D.c D.A.ℓ f.buf (batch D t) (pack D t/2) (256*pairX D t + 128*h + r) (16*m+z)
  refine packet (f:=values) read shared_length ?_ (fun _ _ _ _ => fits) hr
  intro row hrow z hz y hy
  have fromSite : FromTile D H u f i ((16*m+z)/64) e := by
    rw [show (16*m+z)/64 = m/4 by omega]; exact src
  have pos := score_rows (i:=i) (b:=b) (d:=d) ht cta plane hm hrow hz hy
  have feed := pos.supply hu hi all cf read fromSite
  rw [pos.key even cta hh plane hi] at feed
  exact feed

theorem score_cols_packet (plane : f = .q ∨ f = .gt)
    (read : H.X.ev e = .unit q ⟨(Product.score t a (f.start 0) d m).cols h,
      .read .weak (.feed .src) v⟩)
    (src : FromTile D H u f i (m/4) e) (hr : r < 64) :
    ∃ w, v.part 256 r = some w ∧ ∀ z < 16, bits w (16*z) 16 =
      input D.c D.A.ℓ f.buf (batch D t) (4*pack D t+r%4) (32*i + 16*h + r/4) (16*m+z) := by
  let values := fun r z => input D.c D.A.ℓ f.buf (batch D t) (4*pack D t+r%4) (32*i + 16*h + r/4) (16*m+z)
  refine packet (f:=values) read shared_length ?_ (fun _ _ _ _ => fits) hr
  intro row hrow z hz y hy
  have fromSite : FromTile D H u f i ((16*m+z)/64) e := by
    rw [show (16*m+z)/64 = m/4 by omega]; exact src
  have pos := score_cols (i:=i) (a:=a) (d:=d) ht cta plane hm hrow hz hy
  have feed := pos.supply hu hi all cf read fromSite
  rw [pos.query even cta hh plane hi] at feed
  exact feed

theorem kv_cols_packet (plane : f = .g ∨ f = .qt)
    (read : H.X.ev e = .unit q ⟨(Product.kv t a (f.start 0) m acc).cols h,
      .read .weak (.feed .src) v⟩)
    (src : FromTile D H u f i 0 e) (hr : r < 64) :
    ∃ w, v.part 256 r = some w ∧ ∀ z < 16, bits w (16*z) 16 =
      input D.c D.A.ℓ f.buf (batch D t) (4*pack D t+(16*m+z)%4) (32*i+(16*m+z)/4) (64*h+r) := by
  let values := fun r z => input D.c D.A.ℓ f.buf (batch D t) (4*pack D t+(16*m+z)%4) (32*i+(16*m+z)/4) (64*h+r)
  refine packet (f:=values) read shared_length ?_ (fun _ _ _ _ => fits) hr
  intro row hrow z hz y hy
  have pos := kv_cols (i:=i) (a:=a) (acc:=acc) ht cta plane hm hrow hz hy
  have feed := pos.supply hu hi all cf read src
  rw [pos.packed even cta hh plane hi] at feed
  exact feed

theorem dq_cols_packet (hj : j < 2)
    (read : H.X.ev e = .unit q ⟨(Product.dq t j m acc).cols h,
      .read .weak (.feed .src) v⟩)
    (src : FromTile D H u .kt i 0 e) (hr : r < 64) :
    ∃ w, v.part 256 r = some w ∧ ∀ z < 16, bits w (16*z) 16 =
      input D.c D.A.ℓ .k (batch D t) (pack D t/2) (256*pairX D t+(128*j+16*m+z)) (64*h+r) := by
  let values := fun r z => input D.c D.A.ℓ .k (batch D t) (pack D t/2) (256*pairX D t+(128*j+16*m+z)) (64*h+r)
  refine packet (f:=values) read shared_length ?_ (fun _ _ _ _ => fits) hr
  intro row hrow z hz y hy
  have pos := dq_cols (i:=i) (acc:=acc) ht cta hj hm hrow hz hy
  have feed := pos.supply hu hi all cf read src
  rw [pos.keys even cta hh hi] at feed
  exact feed

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.score_rows_packet
#print axioms Lachesis.Backward.Main.Load.score_cols_packet
#print axioms Lachesis.Backward.Main.Load.kv_cols_packet
#print axioms Lachesis.Backward.Main.Load.dq_cols_packet
