import Kernels.FA4Backward.Main.ComputeValue

/-! # The unique producing lane, turn and column for a Pair

The key chooses the rank and the row within the warpgroup. The
query selects a turn, one of the two warpgroups and one of the
two transfers. The head's low bits finish the column index.
This includes padding and the masked part of the first turn. -/

namespace Lachesis.Backward.Main.Compute
open Front Setup

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {S : Launches} {D : Setup S} {b h q k : Nat}

structure Producer (D : Setup S) where
  t : S.Thread
  i : Nat
  g : Nat
  j : Nat
  active : Active D t
  lo : 4 ≤ warp t
  hi : warp t < 12
  turn : i < work D t
  half : g < 2
  col : j < 32

theorem Producer.bounds (p : Producer D) :
    let e := element D p.t p.i p.g p.j
    Load.batch D p.t < D.c.batch ∧ e.h < D.c.channels .q ∧ e.i < D.c.queries ∧
      e.j < D.c.padded .k ∧ firstQuery D.c e.j ≤ e.i := by
  obtain ⟨pack,batch⟩ := Load.grid p.active
  have tile := tile_lt p.turn
  have group := group_bound p.t
  have half := p.half
  have col := p.col
  unfold Call.tiles at tile
  unfold Call.packs at pack
  dsimp only [element,Mask.token,Call.channels]
  refine ⟨batch,by omega,by omega,(key_bounds p.active).1,?_⟩
  have key_eq := (key_bounds p.active).2
  unfold firstTile firstQuery
  rw [key_eq]
  omega

theorem Producer.indices (p : Producer D) (batch : Load.batch D p.t = b)
    (e : element D p.t p.i p.g p.j = ⟨h,q,k⟩) :
    block p.t = linearIndex (2*D.c.pairs,D.c.packs,D.c.batch) (k/128,h/4,b) ∧
    tid p.t = 128*(2-q%16/8)+k%128 ∧
    p.i = q/32-firstQuery D.c k/32 ∧ p.g = q%32/16 ∧ p.j = 4*(q%8)+h%4 := by
  obtain ⟨head,query,ke⟩ := Term.mk.inj e
  change 4*Load.pack D p.t+p.j%4 = h at head
  change Mask.token (firstTile D p.t+p.i) (Final.group p.t) p.g p.j = q at query
  change key D p.t = k at ke
  have first : firstTile D p.t = firstQuery D.c k/32 := by
    rw [← ke]
    unfold firstTile firstQuery
    rw [(key_bounds p.active).2]
    omega
  rw [first,Mask.token,Final.group_tid] at query
  unfold key at ke
  obtain ⟨_,_,_,_,_,_,cta⟩ := D.main_bounds p.t p.active.launch
  change block p.t = linearIndex (2*D.c.pairs,D.c.packs,D.c.batch)
    (2*pairX D p.t+block p.t%2,Load.pack D p.t,Load.batch D p.t) at cta
  rw [batch,show Load.pack D p.t = h/4 by omega,
    show 2*pairX D p.t+block p.t%2 = k/128 by omega] at cta
  have lo := p.lo
  have hi := p.hi
  have half := p.half
  have col := p.col
  unfold warp at lo hi
  exact ⟨cta,by omega,by omega,by omega,by omega⟩

private theorem Producer.same {x y : Producer D}
    (ht : x.t = y.t) (hi : x.i = y.i) (hg : x.g = y.g) (hj : x.j = y.j) : x = y := by
  obtain ⟨t,i,g,j,_,_,_,_,_,_⟩ := x
  obtain ⟨u,o,r,z,_,_,_,_,_,_⟩ := y
  dsimp only at ht hi hg hj
  subst u o r z
  rfl

theorem producer (D : Setup S) (hb : b < D.c.batch) (hh : h < D.c.channels .q)
    (hq : q < D.c.queries) (hk : k < D.c.padded .k) (first : firstQuery D.c k ≤ q) :
    ∃! p : Producer D, Load.batch D p.t = b ∧ element D p.t p.i p.g p.j = ⟨h,q,k⟩ := by
  have hp : k/256 < D.c.pairs := by change k < 256*D.c.pairs at hk; omega
  have hr : k%256/128 < 2 := by omega
  have ha : h/4 < D.c.packs := by
    change h < 8*D.c.heads at hh
    unfold Call.packs
    omega
  obtain ⟨t,⟨ht,cta,seat⟩,_⟩ :=
    D.main_thread hp hr ha hb (i:=128*(2-q%16/8)+k%128) (by omega)
  obtain ⟨_,pair,pack,batch,rank⟩ := D.pair_coords t hp hr ha cta
  change pairX D t = k/256 at pair
  change Load.pack D t = h/4 at pack
  have start : firstTile D t = firstQuery D.c k/32 := by
    rw [firstTile,pair]
    unfold firstQuery
    omega
  let i := q/32-firstQuery D.c k/32
  let g := q%32/16
  let j := 4*(q%8)+h%4
  have run : i < work D t := by
    have full := D.inv.sizes.full
    rw [work,start,Call.tiles]
    unfold i
    omega
  let p : Producer D := ⟨t,i,g,j,⟨ht⟩,by unfold warp; omega,by unfold warp; omega,run,
    by unfold g; omega,by unfold j; omega⟩
  refine ⟨p,⟨batch,?_⟩,?_⟩
  · change element D t i g j = _
    rw [element,pack,Mask.token,start,Final.group_tid,key,pair,rank]
    unfold i g j
    congr 1 <;> omega
  intro v hv
  obtain ⟨blockEq,tidEq,iEq,gEq,jEq⟩ := v.indices hv.1 hv.2
  rw [show 2*(k/256)+k%256/128 = k/128 by omega] at cta
  exact Producer.same (thread_ext (v.active.launch.trans ht.symm)
    (blockEq.trans cta.symm) (tidEq.trans seat.symm)) iEq gEq jEq

end Lachesis.Backward.Main.Compute
#print axioms Lachesis.Backward.Main.Compute.Producer.bounds
#print axioms Lachesis.Backward.Main.Compute.producer
