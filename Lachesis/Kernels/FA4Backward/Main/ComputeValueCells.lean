import Kernels.FA4Backward.Main.ComputeValueStats
import Kernels.FA4Backward.Main.Multiply

/-! # Inverting the score matrix

Row and column here are the 128 by 128 coordinates of one rank's
score tile. Each entry has one producing lane, whose two stores to
tensor memory put it at the corresponding packed position. The dQ
consumer uses the transpose, so the rank and transfer index have
different roles there. -/

namespace Lachesis.Backward.Main.Compute
open Front Setup
open FA4Causal (spot sm)
open private same from Kernels.FA4Backward.Main.ComputeValueOwner

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {S : Launches} {D : Setup S} {t u : S.Thread}
  {a i r c d z y q : Nat}

private theorem at_rank (h : Active D u) (even : block u%2 = 0) (a : Nat) :
    block u+a = linearIndex (2*D.c.pairs,D.c.packs,D.c.batch)
      (2*pairX D u+a,Load.pack D u,Load.batch D u) := by
  obtain ⟨_,_,_,_,_,_,cta⟩ := D.main_bounds u h.launch
  change block u = linearIndex (2*D.c.pairs,D.c.packs,D.c.batch)
    (2*pairX D u+block u%2,Load.pack D u,Load.batch D u) at cta
  rw [even] at cta
  rw [cta]
  simp only [linearIndex]
  omega

theorem Producer.coordinates (p : Producer D) (h : Active D u) (even : block u%2 = 0)
    (ha : a < 2) (cta : block p.t = block u+a) :
    Load.batch D p.t = Load.batch D u ∧
    element D p.t p.i p.g p.j =
      ⟨4*Load.pack D u+p.column%4,32*(firstTile D u+p.i)+p.column/4,
        256*pairX D u+128*a+tid p.t%128⟩ := by
  have hp : pairX D u < D.c.pairs := (D.main_bounds u h.launch).2.1
  obtain ⟨_,pair,pack,batch,rank⟩ := D.pair_coords p.t hp ha (Load.grid h).1
    (cta.trans (at_rank h even a))
  change pairX D p.t = pairX D u at pair
  change Load.pack D p.t = Load.pack D u at pack
  refine ⟨batch,?_⟩
  rw [element,pack,show p.column%4 = p.j%4 by unfold column; omega,
    key,rank,firstTile,pair]
  rfl

theorem Producer.split (p : Producer D) :
    tid p.t = 128*(2-p.column/32%2)+tid p.t%128 ∧
    p.g = p.column/64 ∧ p.j = p.column%32 ∧
    32*Final.group p.t+p.j = p.column%64 := by
  have lo := p.lo
  have hi := p.hi
  have g := p.half
  have j := p.col
  unfold warp at lo hi
  unfold column
  rw [Final.group_tid]
  exact ⟨by omega,by omega,by omega,by omega⟩

/-- Inverse at every column and row of both ranks, including rows
beyond the key length. -/
theorem at_cell (h : Active D u) (even : block u%2 = 0) (hi : i < work D u)
    (ha : a < 2) (hr : r < 128) (hc : c < 128) :
    ∃! p : Producer D, block p.t = block u+a ∧ p.i = i ∧ tid p.t%128 = r ∧ p.column = c := by
  have hp : pairX D u < D.c.pairs := (D.main_bounds u h.launch).2.1
  obtain ⟨pack,batch⟩ := Load.grid h
  obtain ⟨v,⟨hv,cta,seat⟩,_⟩ := D.main_thread hp ha pack batch
    (i:=128*(2-c/32%2)+r) (by omega)
  have blockEq := cta.trans (at_rank h even a).symm
  obtain ⟨_,pair,_,_,_⟩ := D.pair_coords v hp ha pack cta
  change pairX D v = pairX D u at pair
  have run : i < work D v := by rw [work,firstTile,pair]; exact hi
  let p : Producer D := ⟨v,i,c/64,c%32,⟨hv⟩,by unfold warp; omega,by unfold warp; omega,
    run,by omega,by omega⟩
  refine ⟨p,⟨blockEq,rfl,?_,?_⟩,?_⟩
  · change tid v%128 = _
    omega
  · change 32*Final.group v + 64*(c/64) + c%32 = c
    rw [Final.group_tid]
    omega
  rintro x ⟨bx,ix,rx,cx⟩
  obtain ⟨tx,gx,jx,_⟩ := x.split
  rw [rx,cx] at tx
  rw [cx] at gx jx
  exact same (thread_ext (x.active.launch.trans hv.symm)
    (bx.trans blockEq.symm) (tx.trans seat.symm)) ix gx jx

theorem Producer.score_slot (p : Producer D) (h : Active D u) (cta : block p.t = block u+a)
    {x : Mma} (layout : PairedLayout x) (hm : x.m = 256) (hd : x.d = 256*d) :
    (Reduce.cells p.t (readCol p.t d p.g) 32)[p.j]? =
      (outFp u a x)[128*(tid p.t%128)+p.column]? := by
  rw [layout.out_get u a (by omega : tid p.t%128 < x.m/2) p.column_lt,
    layout.wide hm,h.launch,hd,← cta,Reduce.cells,List.getElem?_map,List.getElem?_range p.col,
    Option.map_some]
  dsimp only
  rw [show 32*(warp p.t%4)+lane p.t = tid p.t%128 by unfold warp lane; omega,
    show readCol p.t d p.g + p.j = 256*d+p.column by unfold readCol column; omega]

/-- Pairing consecutive bf16 operands gives exactly the packed A
footprint of a dK or dV multiply. -/
theorem Producer.packed_slot (p : Producer D) (h : Active D u) (cta : block p.t = block u+a)
    (d : Nat) (hz : z < 16) (col : p.column = 16*i+z) :
    (Reduce.cells p.t (writeCol p.t d p.g) 16)[p.j/2]? =
      (packedFp u a (256*d+8*i))[8*(tid p.t%128)+z/2]? ∧ p.j%2 = z%2 := by
  have hj := p.col
  constructor
  · rw [packedFp_get (by omega : tid p.t%128 < 128) hz,h.launch,← cta,Reduce.cells,
      List.getElem?_map,List.getElem?_range (by omega : p.j/2 < 16),Option.map_some]
    rw [show 32*(warp p.t%4)+lane p.t = tid p.t%128 by unfold warp lane; omega,
      show writeCol p.t d p.g + p.j/2 = 256*d+(16*i+z)/2 by
        unfold writeCol
        unfold column at col
        omega]
  rw [← p.parity,col]
  omega

/-- The dQ consumer is in the rank selected by the transfer
half. The two source ranks use adjacent 16384-byte windows there. -/
theorem Producer.route (p : Producer D) (even : block u%2 = 0) (hq : q < 2)
    (cta : block p.t = block u+q) :
    (if p.g = block p.t%2 then (block p.t,181248+16384*p.g)
      else (Issuer.other p.t,landing p.t)) = (block u+p.g,landing p.t) := by
  have hg := p.half
  unfold Issuer.other Issuer.rank landing
  split <;> congr 1 <;> omega

theorem Producer.dq_slot (p : Producer D) (h : Active D u) (even : block u%2 = 0)
    (hq : q < 2) (cta : block p.t = block u+q) (acc : Bool)
    (hz : z < 16) (row : tid p.t%128 = 16*i+z) (hy : y < 2) :
    ((Product.dq u q i acc).rows p.g)[2*(16*(p.column%64)+z)+y]? =
      some (some 1,sm (block u+p.g) (landing p.t +
        spot (tid p.t%128) (32*Final.group p.t+p.j) y)) := by
  change (sharedFp u p.g 64 (fun r k b => 181248+spot (128*q+16*i+k) r b))[2*(16*(p.column%64)+z)+y]? = _
  rw [sharedFp_get (by omega : p.column%64 < 64) hz hy]
  rw [h.launch,landing,show block p.t%2 = q by omega,p.split.2.2.2,
    show 128*q+16*i+z = 128*q+tid p.t%128 by omega,
    spot_group (by omega : p.column%64 < 64) hy,Nat.add_assoc 181248]

end Lachesis.Backward.Main.Compute
#print axioms Lachesis.Backward.Main.Compute.at_cell
#print axioms Lachesis.Backward.Main.Compute.Producer.score_slot
#print axioms Lachesis.Backward.Main.Compute.Producer.packed_slot
#print axioms Lachesis.Backward.Main.Compute.Producer.dq_slot
