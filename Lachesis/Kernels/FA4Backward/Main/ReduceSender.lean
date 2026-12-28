import Kernels.FA4Backward.Main.ReduceAddress

/-! # Inverting a dQ update

The label selects the key pair. The address within the dQ plane
determines the pack, rank, query tile, strip and word. Subtract the
pair's first query tile to recover the loop index. The only issuing
lane at that site is the elected lane of warp zero. -/

namespace Lachesis.Backward.Main.Reduce
open Front Setup

set_option maxHeartbeats 800000
set_option maxRecDepth 8192

variable {S : Launches} {D : Setup S} {t : S.Thread} {y : Cell} {l i s j : Nat}

/-- Interpret any word in a bulk destination in terms of the issuer. -/
theorem target (h : Active D t) (hi : i < work D t) (hs : s < 8) (hj : j < 1024) :
    let y := Strips.queryCell (Load.batch D t) (Load.pack D t) (tile D t i) (block t%2) s j
    y.Valid D.c ∧ pairX D t ∈ labels D.c y ∧ writer D.c y (pairX D t) = block t ∧
      accumulator D.c y = dest D t i s + 4*j := by
  obtain ⟨ht,hb⟩ := Load.grid h
  obtain ⟨_,hp,hr,_,_,_,eq⟩ := D.main_bounds t h.launch
  have low : firstQuery D.c (256*pairX D t)/32 ≤ tile D t i := Nat.le_add_right _ _
  obtain ⟨a,b,c,d⟩ := Strips.query D.inv.sizes hb ht hp hr low (tile_lt hi) hs hj
  intro y
  rw [dest_eq]
  exact ⟨a,b,c.trans eq.symm,d⟩

theorem sender_indices (h : Active D t) (hy : y.Valid D.c) (hx : y.x = .q)
    (label : pairX D t = l) (hi : i < work D t) (hs : s < 8) (hj : j < 1024)
    (eq : accumulator D.c y = dest D t i s + 4*j) :
    writer D.c y l = block t ∧ y.i/32-firstQuery D.c (256*l)/32 = i ∧
      y.e%64/8 = s ∧ Strips.queryWord y = j := by
  obtain ⟨valid,_,owner,addr⟩ := target h hi hs hj
  have same := Layout.accumulator_unique D.inv.sizes (Layout.stored hy) (Layout.stored valid)
    hx (by rw [eq,addr]; unfold Front.Apart; omega)
  have coords := Strips.query_coords (Load.batch D t) (Load.pack D t) (tile D t i)
    (Nat.mod_lt (block t) Nat.two_pos) hs hj
  rw [← same,label] at owner
  rw [← same] at coords
  refine ⟨owner,?_,coords.2.2.2.1,coords.2.2.2.2.1⟩
  rw [coords.2.1,tile,firstTile,label]
  omega

/-- One issuing lane, active iteration, strip and word per dQ label.
There is no assumption about the order of reductions at that word. -/
theorem sender (D : Setup S) (hy : y.Valid D.c) (hx : y.x = .q) (hl : l ∈ labels D.c y) :
    ∃! w : S.Thread × Nat × Nat × Nat, Active D w.1 ∧
      warp w.1 = 0 ∧ lane w.1 = leader D w.1 ∧ pairX D w.1 = l ∧
      w.2.1 < work D w.1 ∧ w.2.2.1 < 8 ∧ w.2.2.2 < 1024 ∧
      accumulator D.c y = dest D w.1 w.2.1 w.2.2.1 + 4*w.2.2.2 := by
  obtain ⟨hb,ha,hp,hr,lo,hi,hs,hj,_,owner,eq⟩ := Strips.of_query D.inv.sizes hy hx hl
  obtain ⟨t,⟨ht,ct,tidEq⟩,_⟩ := D.main_thread hp hr ha hb (i:=0) (by decide)
  have wt : warp t = 0 := by unfold warp; omega
  obtain ⟨u,⟨⟨lu,bu,wu⟩,eu⟩,unique⟩ := Active.leader_unique (D:=D) (t:=t) ⟨ht⟩
  have hu : Active D u := ⟨lu.symm.trans ht⟩
  obtain ⟨_,p,a,b,r⟩ := D.pair_coords u hp hr ha (bu.symm.trans ct)
  change pairX D u = _ at p
  change Load.pack D u = _ at a
  change Load.batch D u = _ at b
  let i := y.i/32-firstQuery D.c (256*l)/32
  have first : firstTile D u = firstQuery D.c (256*l)/32 := by rw [firstTile,p]
  have step : i < work D u := by rw [work,first]; unfold i; omega
  have row : tile D u i = y.i/32 := by rw [tile,first]; exact Nat.add_sub_of_le lo
  refine ⟨(u,i,y.e%64/8,Strips.queryWord y),?_,?_⟩
  · have addr : accumulator D.c y =
        dest D u i (y.e%64/8) + 4*Strips.queryWord y := by
      rw [dest_eq,a,b,row,r]
      exact eq
    exact ⟨hu,wu.symm.trans wt,eu,p,step,hs,hj,addr⟩
  rintro ⟨v,k,s,j⟩ ⟨hv,wv,ev,par,act,small,word,addr⟩
  obtain ⟨bv,kv,sv,jv⟩ := sender_indices (t:=v) (i:=k) (s:=s) (j:=j)
    hv hy hx par act small word addr
  have same := unique v ⟨⟨ht.trans hv.launch.symm,ct.trans (owner.symm.trans bv),
    wt.trans wv.symm⟩,ev⟩
  exact Prod.ext same (Prod.ext kv.symm (Prod.ext sv.symm jv.symm))

end Lachesis.Backward.Main.Reduce
#print axioms Lachesis.Backward.Main.Reduce.sender
