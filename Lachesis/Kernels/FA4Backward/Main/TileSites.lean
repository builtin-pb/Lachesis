import Kernels.FA4Backward.Main.TileStep
import Kernels.FA4Backward.Main.Work

/-! # The operands for the seven staged tensors

Use the CTA's own register coordinates. Rank selects a row displacement
on K, V, Q and Gᵗ, and the column displacement on Kᵗ, Qᵗ and G. The
shared offsets below are those used in the MMA descriptors. A query
tile number is the one addressed by this copy. In the loop, the Qᵗ
copy works on the preceding tile.
-/

namespace Lachesis.Backward.Main
open Front Setup Script Lachesis.Flow

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {S : Launches} {D : Setup S} {t : S.Thread}
  {i j : Nat} {z : Tile.Plane}

namespace Tile.Plane

def column (z : Plane) (rank j : Nat) : Nat :=
  match z with
  | .qt | .g | .kt => 64*rank
  | _ => 64*j

def row (z : Plane) (rank pair i : Nat) : Nat :=
  match z with
  | .k | .v => 256*pair + 128*rank
  | .kt => 256*pair
  | .qt | .g => 32*i
  | .q | .gt => 32*i + 16*rank

def load (z : Plane) (D : Setup S) (t : S.Thread) (i j : Nat) : Tile :=
  let pack := block t / (2*D.c.pairs) % D.c.packs
  ⟨z,z.column (block t%2) j,z.row (block t%2) (pairX D t) i,
    if z.packed then pack else pack/2,block t / (2*D.c.pairs*D.c.packs)⟩

def start (z : Plane) (j : Nat) : Nat :=
  match z with
  | .q => 1024 + 8192*j
  | .qt => 99328
  | .k => 17408 + 16384*j
  | .kt => 148480
  | .v => 50176 + 16384*j
  | .g => 82944
  | .gt => 115712 + 8192*j

def barrier : Plane → Nat
  | .q | .k => 0
  | .v | .g | .gt => 16
  | .qt => 304
  | .kt => 320

theorem valid (h : Active D t) (z : Plane) (hi : i < D.c.tiles) (hj : j < 2) :
    (z.load D t i j).Valid D.c := by
  obtain ⟨_,hp,hr,ha,hb,_⟩ := D.main_bounds t h.launch
  have hx : pairX D t < D.c.pairs := hp
  have sizes := Layout.widths D.inv.sizes
  refine ⟨?_,?_,?_,hb⟩
  · change z.column (block t%2) j = 0 ∨ z.column (block t%2) j = 64
    cases z <;> simp only [column] <;> omega
  · change z.row (block t%2) (pairX D t) i < 2^31
    cases z <;> simp only [row] <;> omega
  dsimp only [load,groups]
  split
  · exact ha
  unfold Call.packs at ha ⊢
  omega

theorem fits (D : Setup S) (t : S.Thread) (z : Plane) (i : Nat) (hj : j < 2) :
    z.start j + (z.load D t i j).credit ≤ 231424 ∧ z.start j%1024 = 0 ∧
    z.barrier+8 ≤ 231424 ∧ z.barrier%8 = 0 := by
  simp only [Tile.credit,load]
  cases z <;> interval_cases j <;> decide

theorem packed_live {r : Tile.Index} (hi : i < D.c.tiles) (hz : z.packed)
    (hr : r ∈ (z.load D t i j).indices) : (z.load D t i j).live D.c r := by
  have lim : r.1 < z.rows := (Tile.mem_indices.mp hr).1
  have ht : 32*i+32 ≤ D.c.queries := by unfold Call.tiles at hi; omega
  simp only [Tile.live,decide_eq_true_eq,Tile.token,load,length,hz,↓reduceIte]
  cases z <;> simp [packed,buf,rows,height,row] at hz lim ⊢ <;> omega

end Tile.Plane

variable {pc m n : Nat} {K : State → Prop} {b : Regs} {dst src mb : Src Reg}
  {cs : List (Src Reg)} {log : List Record} {f : List Act} {done : List Record → Prop}

/-- Use `j = 0` on the taller boxes. It selects the half (0 or 1)
on the shorter ones. The caller supplies the instruction operands
through its register bank. Alignment, allocation and credit follow
from the selected plane. -/
theorem Active.load_tile (h : Active D t) (z : Tile.Plane)
    (hi : i < D.c.tiles) (hj : j < 2)
    (hp : Nat.blt pc 3164 = true)
    (hc : backward.line pc = (none,.cpBulk .cluster (.sp .global)
      dst src (.tile [cs]) (some mb) none false))
    (hd : opd (block t%2*PTX.ctaSharedWindow) b dst = some (base t + z.start j))
    (hs : opd (block t%2*PTX.ctaSharedWindow) b src = some (mapAt z.slot))
    (hm : opd (block t%2*PTX.ctaSharedWindow) b mb = some (base t+z.barrier))
    (hv : vals (block t%2*PTX.ctaSharedWindow) b cs = some (z.load D t i j).coords)
    (cont : ∀ u, (script t done).Walk t K n (pc+1) m b f
      (Tile.record D t (z.load D t i j) (z.start j) z.barrier u :: log)) :
    (script t done).Walk t K (n+1) pc m b
      (.tile D t (z.load D t i j) (z.start j) z.barrier :: f) log := by
  obtain ⟨room,align,bar,aligned⟩ := z.fits D t i hj
  exact h.tile (z.valid h hi hj) hp hc hd hs hm hv room align bar aligned cont

end Lachesis.Backward.Main
#print axioms Lachesis.Backward.Main.Active.load_tile
