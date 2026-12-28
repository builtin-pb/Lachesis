import Kernels.FA4Backward.Main.FinalAddress

/-! # Inverting a key or value update

For a specified label and accumulator address, recover the only
permitted issuing lane, strip and word. This is a statement about
the guards of the four issue sites. It includes the padded rows and
requires neither progress nor a choice of RMW order. -/

namespace Lachesis.Backward.Main.Final
open Front Setup

set_option maxHeartbeats 800000
set_option maxRecDepth 8192

variable {S : Launches} {D : Setup S} {t : S.Thread} {y : Cell} {l s j : Nat}

/-- The low parity of the pack identifies a contributor. The
destination address within the buffer forces all
remaining indices on a valid strip. -/
theorem sender_indices (h : Active D t) (hy : y.Valid {D.c with keys := D.c.padded .k})
    (hx : y.x ≠ .q) (label : Load.pack D t%2 = l) (hs : s < 2) (hj : j < 4096)
    (eq : accumulator D.c y = dest D t y.x s + 4*j) :
    writer D.c y l = block t ∧ y.e/64 = group t ∧ y.e%64/32 = s ∧ Strips.keyWord y = j := by
  obtain ⟨valid,_,owner,addr⟩ := target h hx hs hj
  have same := Layout.accumulator_unique D.inv.sizes hy valid rfl (by
    rw [eq,addr]
    unfold Front.Apart
    omega)
  have atCell := Strips.key_coords y.x (Load.batch D t) (Load.pack D t) (pairX D t)
    (Nat.mod_lt (block t) Nat.two_pos) (show group t < 2 from Nat.mod_lt _ Nat.two_pos) hs hj
  rw [← same,label] at owner
  rw [← same] at atCell
  exact ⟨owner,atCell.2.2.1,atCell.2.2.2.1,atCell.2.2.2.2.1⟩

/-- Warp 4 handles the upper half and warp 8 the lower. An election
then fixes the same lane for either strip at that warp. -/
theorem sender (D : Setup S) (hy : y.Valid {D.c with keys := D.c.padded .k})
    (hx : y.x ≠ .q) (hl : l ∈ labels D.c y) :
    ∃! w : S.Thread × Nat × Nat, Active D w.1 ∧
      4 ≤ warp w.1 ∧ warp w.1 < 12 ∧ warp w.1%4 = 0 ∧ lane w.1 = leader D w.1 ∧
      Load.pack D w.1%2 = l ∧ w.2.1 < 2 ∧ w.2.2 < 4096 ∧
      accumulator D.c y = dest D w.1 y.x w.2.1 + 4*w.2.2 := by
  obtain ⟨hb,ha,hp,hr,_,hg,hs,hj,parity,_,owner,eq⟩ := Strips.of_key D.inv.sizes hy hx hl
  obtain ⟨t,⟨ht,ct,tidEq⟩,_⟩ := D.main_thread hp hr ha hb
    (i:=128*(2-y.e/64)) (by omega)
  obtain ⟨lo,hi,sel,grp⟩ : 4 ≤ warp t ∧ warp t < 12 ∧ warp t%4 = 0 ∧ group t = y.e/64 := by
    unfold group warp
    omega
  obtain ⟨u,⟨⟨lu,bu,wu⟩,eu⟩,unique⟩ := Active.leader_unique (D:=D) (t:=t) ⟨ht⟩
  have hu : Active D u := ⟨lu.symm.trans ht⟩
  have gu : group u = y.e/64 := by rw [← grp,group,group,wu]
  obtain ⟨_,p,a,b,r⟩ := D.pair_coords u hp hr ha (bu.symm.trans ct)
  change pairX D u = _ at p
  change Load.pack D u = _ at a
  change Load.batch D u = _ at b
  refine ⟨(u,y.e%64/32,Strips.keyWord y),?_,?_⟩
  · have lp : Load.pack D u%2 = l := by rw [a]; exact parity
    have addr : accumulator D.c y =
        dest D u y.x (y.e%64/32) + 4*Strips.keyWord y := by
      rw [dest_eq,a,b,p,r,gu]
      exact eq
    exact ⟨hu,wu ▸ lo,wu ▸ hi,wu ▸ sel,eu,lp,hs,hj,addr⟩
  rintro ⟨v,s,j⟩ ⟨hv,lo',hi',sel',ev,par,small,word,addr⟩
  obtain ⟨bv,gv,sv,jv⟩ := sender_indices (t:=v) (s:=s) (j:=j) hv hy hx par small word addr
  have wv : warp t = warp v := by
    change 4 ≤ warp v at lo'
    change warp v < 12 at hi'
    change warp v%4 = 0 at sel'
    unfold group at grp gv
    omega
  have same := unique v ⟨⟨ht.trans hv.launch.symm,ct.trans (owner.symm.trans bv),wv⟩,ev⟩
  exact Prod.ext same (Prod.ext sv.symm jv.symm)

end Lachesis.Backward.Main.Final
#print axioms Lachesis.Backward.Main.Final.sender
