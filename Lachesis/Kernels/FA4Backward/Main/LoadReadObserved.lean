import Kernels.FA4Backward.Main.ComputeValueUnit
import Kernels.FA4Backward.Main.ComputeValueTranspose

/-! # The BF16 arguments at the slot selected by a paired MMA

The unit rank chooses A. The high column bit chooses the B source
CTA, hence also the read slot. Each fact applies to all sixteen
multiplicands in the selected row. -/

namespace Lachesis.Backward.Main.Product.Observed
open Front Setup Load

set_option maxHeartbeats 900000
set_option maxRecDepth 8192

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
    {o : H.E} {n j m l i a b d r q : Nat} {f : Tile.Plane}
    {y : Told} {v : Pick} {acc : Bool}

theorem score_rows (obs : Observed H (score t (f.start 0) b d m) n j y v o)
    (ht : Active D t) (hu : Active D u) (even : block t%2 = 0)
    (cta : block u = block t+j) (hj : j < 2) (hi : i < D.c.tiles) (hm : m < 8)
    (all : S.prog.Executes H.runs H.X) (cf : Confined D.c D.A.ℓ H.X)
    (plane : f = .k ∨ f = .v)
    (src : ∀ e, H.X.ev e = .unit o ⟨(score t (f.start 0) b d m).rows j,
      .read .weak (.feed .src) (y.unit j 0)⟩ → FromTile D H u f i (m/4) e)
    (hr : r < 128) :
    ∀ z < 16, (y.unit j 0).part 16 (16*r+z) =
      some (input D.c D.A.ℓ f.buf (batch D t) (pack D t/2)
        (256*pairX D t + 128*j + r) (16*m+z)) := by
  obtain ⟨e,read⟩ := obs.loadA
  refine Compute.packet_parts ?_
  exact score_rows_packet ht hu even cta hj hi hm all cf plane
    read (src e read) hr

theorem score_cols (obs : Observed H (score t a (f.start 0) d m) n j y v o)
    (ht : Active D t) (hu : Active D u) (even : block t%2 = 0)
    (cta : block u = block t+l/64) (hi : i < D.c.tiles) (hm : m < 8)
    (all : S.prog.Executes H.runs H.X) (cf : Confined D.c D.A.ℓ H.X)
    (plane : f = .q ∨ f = .gt)
    (src : ∀ e, H.X.ev e = .unit o ⟨(score t a (f.start 0) d m).cols (l/64),
      .read .weak (.feed .src) (y.unit j (1+l/64))⟩ → FromTile D H u f i (m/4) e)
    (hl : l < 128) :
    ∀ z < 16, (y.unit j (1+l/64)).part 16 (16*(l%64)+z) =
      some (input D.c D.A.ℓ f.buf (batch D t) (4*pack D t+l%4)
        (32*i+l/4) (16*m+z)) := by
  obtain ⟨e,read⟩ := obs.loadB hl
  refine Compute.packet_parts ?_
  have entry := score_cols_packet ht hu even cta (by omega) hi hm all cf plane
    read (src e read) (Nat.mod_lt l (by decide : 0 < 64))
  rw [show l%64%4 = l%4 by omega,
    show 32*i + 16*(l/64) + l%64/4 = 32*i+l/4 by omega] at entry
  exact entry

theorem kv_cols (obs : Observed H (kv t a (f.start 0) m acc) n j y v o)
    (ht : Active D t) (hu : Active D u) (even : block t%2 = 0)
    (cta : block u = block t+l/64) (hi : i < D.c.tiles) (hm : m < 8)
    (all : S.prog.Executes H.runs H.X) (cf : Confined D.c D.A.ℓ H.X)
    (plane : f = .g ∨ f = .qt)
    (src : ∀ e, H.X.ev e = .unit o ⟨(kv t a (f.start 0) m acc).cols (l/64),
      .read .weak (.feed .src) (y.unit j (1+l/64))⟩ → FromTile D H u f i 0 e)
    (hl : l < 128) :
    ∀ z < 16, (y.unit j (1+l/64)).part 16 (16*(l%64)+z) =
      some (input D.c D.A.ℓ f.buf (batch D t) (4*pack D t+(16*m+z)%4)
        (32*i+(16*m+z)/4) l) := by
  obtain ⟨e,read⟩ := obs.loadB hl
  refine Compute.packet_parts ?_
  have entry := kv_cols_packet ht hu even cta (by omega) hi hm all cf plane
    read (src e read) (Nat.mod_lt l (by decide : 0 < 64))
  rw [Nat.div_add_mod] at entry
  exact entry

theorem dq_cols (obs : Observed H (dq t q m acc) n j y v o)
    (ht : Active D t) (hu : Active D u) (even : block t%2 = 0)
    (cta : block u = block t+l/64) (hi : i < D.c.tiles) (hm : m < 8)
    (all : S.prog.Executes H.runs H.X) (cf : Confined D.c D.A.ℓ H.X)
    (plane : q < 2)
    (src : ∀ e, H.X.ev e = .unit o ⟨(dq t q m acc).cols (l/64),
      .read .weak (.feed .src) (y.unit j (1+l/64))⟩ → FromTile D H u .kt i 0 e)
    (hl : l < 128) :
    ∀ z < 16, (y.unit j (1+l/64)).part 16 (16*(l%64)+z) =
      some (input D.c D.A.ℓ .k (batch D t) (pack D t/2)
        (256*pairX D t+(128*q+16*m+z)) l) := by
  obtain ⟨e,read⟩ := obs.loadB hl
  refine Compute.packet_parts ?_
  have entry := dq_cols_packet ht hu even cta (by omega) hi hm all cf plane
    read (src e read) (Nat.mod_lt l (by decide : 0 < 64))
  rw [Nat.div_add_mod] at entry
  exact entry

end Lachesis.Backward.Main.Product.Observed
#print axioms Lachesis.Backward.Main.Product.Observed.score_rows
#print axioms Lachesis.Backward.Main.Product.Observed.score_cols
#print axioms Lachesis.Backward.Main.Product.Observed.kv_cols
#print axioms Lachesis.Backward.Main.Product.Observed.dq_cols
