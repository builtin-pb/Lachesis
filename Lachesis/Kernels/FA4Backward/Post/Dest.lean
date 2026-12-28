import Kernels.FA4Backward.Post.Addresses

/-! # Inverting a converter store

CTA row numbers are interleaved with two query-head bits on Q. On K
and V the last CTA can be short. In both cases the low three row bits
choose the thread group and the next four choose the store instruction.
-/

namespace Lachesis.Backward.Post
open Front Setup

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {S : Launches} {D : Setup S} {x : Grad} {t u : S.Thread} {y : Cell}
  {m a b i j i' j' : Nat}

private theorem thread (hm : m < extent D.c x) (ha : a < D.c.groups x)
    (hb : b < D.c.batch) (hi : i < 128) :
    ∃ t : S.Thread, Active D x t ∧ tile D x t = m ∧ group D x t = a ∧
      batch D x t = b ∧ tid t = i := by
  have ex : ∃! t : S.Thread, t.1.val = launchId x ∧
      block t = linearIndex (extent D.c x,D.c.groups x,D.c.batch) (m,a,b) ∧ tid t = i := by
    cases x with
    | q => exact D.dq_thread hm ha hb hi
    | k => exact D.kv_thread (j:=3) (.inl rfl) hm ha hb hi
    | v => exact D.kv_thread (j:=4) (.inr rfl) hm ha hb hi
  obtain ⟨t,⟨h,idx,ht⟩,_⟩ := ex
  obtain ⟨tile,group,batch⟩ := xyz_coords t hm ha idx
  exact ⟨t,⟨h⟩,tile,group,batch,ht⟩

/-- Every logical result has a live store. The last two indices are
the 32-bit vector element and the BF16 half within that element. -/
theorem store_cell (D : Setup S) (hy : y.Valid D.c) :
    ∃ (t : S.Thread) (j i k : Nat), Active D y.x t ∧ j < 16 ∧
      row t j < left D y.x t ∧ i < 4 ∧ k < 2 ∧
      cell D y.x t (row t j) (column t+(2*i+k)) = y := by
  obtain ⟨x,b,h,q,e⟩ := y
  change b < D.c.batch ∧ h < D.c.channels x ∧ q < D.c.rows x ∧ e < 128 at hy
  obtain ⟨hb,hh,hq,he⟩ := hy
  let r := if x = .q then 4*q+h%4 else q
  let a := if x = .q then h/4 else h
  have bounds : r/128 < extent D.c x ∧ a < D.c.groups x ∧ r < height D.c x := by
    have full := D.inv.sizes.full
    cases x <;> simp only [r,a,extent,height,Call.tiles,Call.groups,Call.packs,Call.rows,
      Call.channels,reduceCtorEq,↓reduceIte] at hh hq ⊢ <;> omega
  obtain ⟨t,ht,tm,ta,tb,tt⟩ := thread (D:=D) bounds.1 bounds.2.1 hb
    (by omega : 16*(r%8)+e/8 < 128)
  have tr : row t (r%128/8) = r%128 := by unfold row; rw [tt]; omega
  have tc : column t+(2*(e%8/2)+e%2) = e := by unfold column; rw [tt]; omega
  refine ⟨t,r%128/8,e%8/2,e%2,ht,by omega,?_,by omega,by omega,?_⟩
  · change row t _ < left D x t
    rw [tr,left,tm]
    omega
  have head : (if x = .q then 4*a+r%128%4 else a) = h := by
    unfold a r
    split_ifs <;> omega
  have token : (if x = .q then 32*(r/128)+r%128/4 else 128*(r/128)+r%128) = q := by
    unfold r
    split_ifs <;> omega
  change cell D x t (row t (r%128/8)) (column t+(2*(e%8/2)+e%2)) = ⟨x,b,h,q,e⟩
  rw [tr,tc,cell,tb,ta,tm,head,token]

/-- Equal vector bases imply the same CTA, thread, and store number.
Use the first BF16 cell as the witness. -/
theorem Active.dest_inj (h : Active D x t) (hu : Active D x u)
    (hj : j < 16) (live : row t j < left D x t)
    (hj' : j' < 16) (live' : row u j' < left D x u)
    (eq : dest D x t j = dest D x u j') : t = u ∧ j = j' := by
  have same : cell D x t (row t j) (column t+0) = cell D x u (row u j') (column u+0) := by
    by_contra ne
    have bad := Layout.result_disjoint
      (h.valid live (by unfold column; omega : column t+0 < 128))
      (hu.valid live' (by unfold column; omega : column u+0 < 128)) rfl ne
    change Apart (dest D x t j) 2 (dest D x u j') 2 at bad
    rw [eq] at bad
    unfold Apart at bad
    omega
  have first := h.store_indices hj (by decide : 0 < 8)
  rw [same] at first
  obtain ⟨b,t1,s,_⟩ := first
  obtain ⟨b',t2,s',_⟩ := hu.store_indices hj' (by decide : 0 < 8)
  exact ⟨Setup.thread_ext (h.launch.trans hu.launch.symm) (b.trans b'.symm)
    (t1.symm.trans t2),s.symm.trans s'⟩

/-- Since vector bases are aligned even on the last live row, a
single shared byte identifies the store and its element. -/
theorem Active.dest_overlap (h : Active D x t) (hu : Active D x u)
    (hj : j < 16) (live : row t j < left D x t) (hi : i < 4)
    (hj' : j' < 16) (live' : row u j' < left D x u) (hi' : i' < 4)
    (meet : ¬Apart (dest D x t j+i*4) 4 (dest D x u j'+i'*4) 4) :
    t = u ∧ j = j' ∧ i = i' := by
  have al := (h.dest_access live).align
  have al' := (hu.dest_access live').align
  unfold Apart at meet
  have eq : dest D x t j = dest D x u j' := by omega
  obtain ⟨thread,store⟩ := h.dest_inj hu hj live hj' live' eq
  exact ⟨thread,store,by omega⟩

end Lachesis.Backward.Post

#print axioms Lachesis.Backward.Post.store_cell
#print axioms Lachesis.Backward.Post.Active.dest_overlap
