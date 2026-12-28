import Kernels.FA4Backward.Main.LoadBulk
import Kernels.FA4Backward.Main.ReduceTensor

/-! # The eight dQ reductions of a tile

Each rank owns 8192 words at the query tile. The rank changes the
destination, while the source cycles twice over the same four buffers.
-/

namespace Lachesis.Backward.Main.Reduce
open Front Setup Script Lachesis.Flow

set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

variable {S : Launches} {t : S.Thread} {D : Setup S} {i j z : Nat}

def high (D : Setup S) (t : S.Thread) :=
  D.c.stride (.accum .q)*Load.pack D t + D.c.plane (.accum .q)*Load.batch D t

def tile (D : Setup S) (t : S.Thread) (i : Nat) := firstTile D t+i

def origin (D : Setup S) (t : S.Thread) (i : Nat) :=
  D.c.base (.accum .q) + (high D t + tile D t i * 16384)*4

def rankBase (D : Setup S) (t : S.Thread) (i : Nat) :=
  origin D t i + (block t%2*8192)*4

def dest (D : Setup S) (t : S.Thread) (i j : Nat) := rankBase D t i + 4096*j
def source (j : Nat) := 215040 + 4096*(j%4)
def offset (t : S.Thread) (j z : Nat) := tid t*16 + (source j+2048*z)

theorem tile_lt (hi : i < work D t) : tile D t i < D.c.tiles := by
  unfold work at hi
  unfold tile
  omega

theorem dest_eq (D : Setup S) (t : S.Thread) (i j : Nat) :
    let x := Buffer.accum .q
    dest D t i j = D.c.base x + 4*(Load.batch D t*D.c.plane x +
      Load.pack D t*D.c.stride x + (16384*tile D t i + 8192*(block t%2) + 1024*j)) := by
  dsimp only [dest,rankBase,origin,high]
  ring

theorem inside (h : Active D t) (hi : i < work D t) (hj : j < 8) :
    D.c.base (.accum .q) ≤ dest D t i j ∧
    dest D t i j + 4096 ≤ D.c.base (.accum .q) + D.c.bytes (.accum .q) ∧
    dest D t i j < 2^64 ∧ dest D t i j % 16 = 0 := by
  obtain ⟨hp,hb⟩ := Load.grid h
  have hw := (Layout.query_tile D.inv.sizes (tile_lt hi) (Nat.mod_lt (block t) Nat.two_pos)
    hj (j:=1023) (by decide)).1
  have bound := Lachesis.Real.mix_lt (y':=0)
    (Lachesis.Real.mix_lt (y':=0) hw (.inl hp)) (.inl hb)
  change Load.batch D t*D.c.plane (.accum .q) +
      (Load.pack D t*D.c.stride (.accum .q) +
        (16384*tile D t i + 8192*(block t%2) + 1024*j + 1023)) <
        D.c.batch*D.c.plane (.accum .q) + 0 at bound
  have width : D.c.bytes (.accum .q) = 4*(D.c.batch*D.c.plane (.accum .q)) := by
    change D.c.batch*(4*D.c.plane (.accum .q)) = _
    ring
  have last := Layout.end_lt ((D.adm.2.1 D.A (by rw [D.ls]; simp)).2.1)
    D.inv.memory (.accum .q)
  rw [dest_eq,width]
  rw [width] at last
  refine ⟨by omega,by omega,by omega,?_⟩
  have al := (D.inv.memory.allocated (.accum .q)).2.1
  simp only [Call.plane,Call.stride]
  ring_nf
  omega

theorem wide {x y : Nat} (hx : x < 2^31) (hy : y < 2^31) :
    AluOp.apply (.mulWide 32 true) [x,y] = x*y := by
  change ofInt 64 (toInt 32 x * toInt 32 y) = _
  rw [signed_nat hx,signed_nat hy,← Nat.cast_mul]
  exact ofInt_nat (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt hx hy) (by decide))

theorem high_eq (h : Active D t) :
    let x := Buffer.accum .q
    let w := D.c.plane x * Load.batch D t
    AluOp.apply (.mulLo 64) [D.c.plane x,Load.batch D t] = w ∧
    AluOp.apply (.madLo 64) [D.c.stride x,Load.pack D t,w] = high D t := by
  have lim := (inside h h.tiles.1 (j:=0) (by decide)).2.2.1
  unfold dest rankBase origin high at lim
  simp only [high,a_mul,a_mad]
  omega

theorem frame_eq (h : Active D t) (hi : i < work D t) :
    let q := tile D t i
    let v := high D t+q*16384
    AluOp.apply (.setp .gt 32 true) [D.c.tiles,0] = 1 ∧
    AluOp.apply (.min 32 true) [q,D.c.tiles-1] = q ∧
    AluOp.apply (.mulWide 32 true) [q,16384] = q*16384 ∧
    AluOp.apply (.add 64) [high D t,q*16384] = v ∧
    AluOp.apply (.shl 64) [v,2] = v*4 ∧
    AluOp.apply (.add 64) [D.c.base (.accum .q),v*4] = origin D t i ∧
    AluOp.apply (.mulWide 32 true) [block t%2*8192,4] = block t%2*8192*4 ∧
    AluOp.apply (.add 64) [origin D t i,block t%2*8192*4] = rankBase D t i := by
  intro q v
  have lim := (inside h hi (j:=0) (by decide)).2.2.1
  have bound := (Layout.widths D.inv.sizes).2.2.2.1
  have lo : q < D.c.tiles := tile_lt hi
  refine ⟨?_,?_,wide (by omega) (by decide),?_,?_,?_,wide (by omega) (by decide),?_⟩
  · rw [a_gts,signed_nat (by decide),signed_nat (by omega)]; exact ind_one (by omega)
  · change (if decide (toInt 32 (D.c.tiles-1) < toInt 32 q) = true
        then (D.c.tiles-1)%2^32 else q%2^32) = _
    rw [signed_nat (by omega),signed_nat (by omega)]
    simp only [decide_eq_true_eq]
    split <;> omega
  all_goals
    simp only [a_add,a_shl (w:=64) (k:=2) (P:=4) rfl,dest,rankBase,origin,v,q] at lim ⊢
    omega

theorem reach (hw : warp t < 4) (_hj : j < 8) (hz : z < 2) :
    offset t j z + 16 ≤ 231424 ∧ offset t j z%16 = 0 := by
  unfold warp at hw
  unfold offset source
  omega

theorem disp (h : Active D t) (hw : warp t < 4) (hj : j < 8) (hz : z < 2) :
    ofInt 32 (((base t+tid t*16 : Nat) : Int) + ↑(source j+2048*z)) =
      base t + offset t j z := by
  have end' := (reach hw hj hz).1
  exact ofInt_add (by unfold offset; omega) (h.shared_lt (by omega))

theorem src_ok (j : Nat) : source j+4096 ≤ 231424 ∧ source j%16 = 0 := by
  unfold source
  omega

end Lachesis.Backward.Main.Reduce
#print axioms Lachesis.Backward.Main.Reduce.inside
