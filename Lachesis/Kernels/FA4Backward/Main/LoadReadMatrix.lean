import Kernels.FA4Backward.Main.LoadReadPayload
import Kernels.FA4Backward.Main.Multiply
import Kernels.FA4Backward.Main.LoadBulk

/-! # From paired MMA operands to the TMA issuing CTA and coordinates

Number the shared operands exactly as `Product.inputs`: one A of
the unit's own rank and two B operands. The offset is inside that
single raw operand. K, V, Q and transposed G use two copy instructions
per CTA. The remaining three use both ranks to cover the columns.
No ordering premise enters this address calculation. -/

namespace Lachesis.Backward.Main.Load
open Front Setup
open FA4Causal (spot spot2)

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

variable {S : Launches} {D : Setup S} {t u : S.Thread} {h m i j r z y q : Nat}
    {a b d : Nat} {f : Tile.Plane} {acc : Bool} {s : Tile.Index}

/-- `u` is the loader, `i` the absolute query tile, and `j` the load
site within the plane. `fp` is a raw operand of one MMA unit. -/
structure AtByte (D : Setup S) (u : S.Thread) (f : Tile.Plane)
    (i j : Nat) (s : Tile.Index) (fp : List Place) (n : Nat) : Prop where
  site : j < 2
  index : s ∈ (f.load D u i j).indices
  raw : fp[n]? = some (Tile.localAt u (f.start j) s)

private theorem at_shared {g : Nat → Nat → Nat → Nat} {rows : Nat}
    (ht : Active D t) (cta : block u = block t+h) (hr : r < rows)
    (hz : z < 16) (hy : y < 2)
    (hj : j < 2) (index : s.1 < f.rows ∧ s.2.1 < 64 ∧ s.2.2 < 2)
    (addr : g r z y = f.start j + Tile.offset s) :
    AtByte D u f i j s (sharedFp t h rows g) (2*(16*r+z)+y) := by
  refine ⟨hj,Tile.mem_indices.mpr index,?_⟩
  rw [sharedFp_get hr hz hy,Tile.localAt,cta,ht.launch,addr]

theorem score_rows (ht : Active D t) (cta : block u = block t+h)
    (plane : f = .k ∨ f = .v) (hm : m < 8) (hr : r < 128)
    (hz : z < 16) (hy : y < 2) :
    AtByte D u f i ((16*m+z)/64) (r,(16*m+z)%64,y)
      ((Product.score t (f.start 0) b d m).rows h) (2*(16*r+z)+y) := by
  unfold Product.score
  refine at_shared ht cta hr hz hy (by omega) ?_ ?_
  · exact ⟨by rcases plane with rfl|rfl <;> exact hr,Nat.mod_lt _ (by decide),hy⟩
  rcases plane with rfl|rfl <;> rfl

theorem score_cols (ht : Active D t) (cta : block u = block t+h)
    (plane : f = .q ∨ f = .gt) (hm : m < 8) (hr : r < 64)
    (hz : z < 16) (hy : y < 2) :
    AtByte D u f i ((16*m+z)/64) (r,(16*m+z)%64,y)
      ((Product.score t a (f.start 0) d m).cols h) (2*(16*r+z)+y) := by
  unfold Product.score
  refine at_shared ht cta hr hz hy (by omega) ?_ ?_
  · exact ⟨by rcases plane with rfl|rfl <;> exact hr,Nat.mod_lt _ (by decide),hy⟩
  rcases plane with rfl|rfl <;> rfl

theorem kv_cols (ht : Active D t) (cta : block u = block t+h)
    (plane : f = .g ∨ f = .qt) (hm : m < 8) (hr : r < 64)
    (hz : z < 16) (hy : y < 2) :
    AtByte D u f i 0 (16*m+z,r,y)
      ((Product.kv t a (f.start 0) m acc).cols h) (2*(16*r+z)+y) := by
  unfold Product.kv
  refine at_shared ht cta hr hz hy (by decide) ?_ rfl
  refine ⟨?_,hr,hy⟩
  change 16*m+z < f.rows
  have : f.rows = 128 := by rcases plane with rfl|rfl <;> rfl
  omega

theorem dq_cols (ht : Active D t) (cta : block u = block t+h)
    (hq : q < 2) (hm : m < 8) (hr : r < 64) (hz : z < 16) (hy : y < 2) :
    AtByte D u .kt i 0 (128*q+16*m+z,r,y)
      ((Product.dq t q m acc).cols h) (2*(16*r+z)+y) := by
  unfold Product.dq
  refine at_shared ht cta hr hz hy (by decide) ?_ rfl
  exact ⟨show 128*q+16*m+z < 256 by omega,hr,hy⟩

variable {fp : List Place} {n : Nat}

/-- Positions at both ends of a live byte, using the traversed indices
before the async unit's byte map. The numerical value is unchanged by
that map. -/
theorem AtByte.payload (hit : AtByte D u f i j s fp n)
    (hl : (f.load D u i j).live D.c s) :
    (Tile.sources D (f.load D u i j))[Tile.serial s]? =
      some (Tile.host D (f.load D u i j) s) ∧
    (Tile.copied D.c u (f.load D u i j) (f.start j))[Tile.serial s]? = fp[n]? := by
  rw [hit.raw]
  exact Tile.payload D u _ hit.index hl

theorem AtByte.fill (hit : AtByte D u f i j s fp n)
    (dead : ¬(f.load D u i j).live D.c s) :
    (Tile.filled D.c u (f.load D u i j) (f.start j))[
      Tile.serial s - 128*(f.load D u i j).liveRows D.c]? = fp[n]? := by
  rw [hit.raw]
  exact Tile.fill_position u _ hit.index dead

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.score_rows
#print axioms Lachesis.Backward.Main.Load.score_cols
#print axioms Lachesis.Backward.Main.Load.kv_cols
#print axioms Lachesis.Backward.Main.Load.dq_cols
