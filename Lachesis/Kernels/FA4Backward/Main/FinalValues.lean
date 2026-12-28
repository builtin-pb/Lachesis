import Kernels.FA4Backward.Main.FinalStore

/-! # Reading a dK or dV strip from its recorded operations

The spill word index counts 128 vectors per store. Its quotient by
512 selects the store and its residue mod 4 selects the component.
This gives the key row, feature and destination of the corresponding
reduction, including the padding. -/

namespace Lachesis.Backward.Main.Final
open Front Setup Script Lachesis.Flow

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

variable {S : Launches} {t : S.Thread} {D : Setup S}

variable {j r s pc m : Nat} {x : Grad} {rs : List Record}

/-- Extract the actual pair of records. All eight stores use one
load reply. The first store follows the load and wait. -/
theorem Captured.records (c : Captured t pc x s m rs) :
    ∃ u v, rs[0]? = some (Reduce.tcRead t m pc (column t x s) u) ∧
      ∀ j < 8, rs[j+2]? =
        some (Reduce.spill t (offset t x j) (vector u v j)) := by
  obtain ⟨u,v,w,rfl⟩ := c
  refine ⟨u,v,rfl,?_⟩
  intro j hj
  interval_cases j <;> rfl

theorem spill_word (t : S.Thread) (x : Grad) (u : Told) (v : Pick) (j : Nat) (hr : r < 4) :
    ((Reduce.spill t (offset t x j) (vector u v j)).own[0]?).bind (·[r]?) =
      some (.acc ⟨sharedBytes (block t) (src t x+4*(4*(tid t%128)+512*j+r)) 4,
        .write .weak (Reduce.word u v (j*4+r) % 2^32)⟩) := by
  rw [← offset_eq,Nat.mul_comm 4 r]
  interval_cases r <;> rfl

theorem read_word (t : S.Thread) (u : Told) (pc a m : Nat) (hj : j < 32) :
    ((Reduce.tcRead t m pc a u).unit[0]?).bind (·[j]?) =
      some ⟨[(some 1,.cell (block t) (32*(warp t%4)+lane t) (a+j))],
        .read .weak (.feed .tmem) (u.unit 0 j)⟩ := by
  interval_cases j <;> rfl

/-- No floating operation intervenes. If the unit returns a number,
the vector component receives its low 32 bits. -/
theorem Captured.transfer (c : Captured t pc x s m rs) (hj : j < 8) (hr : r < 4) :
    let a := column t x s
    let row := 32*(warp t%4)+lane t
    let idx := 4*(tid t%128)+512*j+r
    ∃ v : Val,
      ((rs[0]?).bind (fun q => q.unit[0]?)).bind (·[j*4+r]?) =
        some ⟨[(some 1,.cell (block t) row (a+(j*4+r)))],.read .weak (.feed .tmem) v⟩ ∧
      ∀ w, v = .num w →
        ((rs[j+2]?).bind (fun q => q.own[0]?)).bind (·[r]?) =
          some (.acc ⟨sharedBytes (block t) (src t x+4*idx) 4,.write .weak (w%2^32)⟩) := by
  obtain ⟨u,v,h0,hj'⟩ := c.records
  intro a row idx
  refine ⟨u.unit 0 (j*4+r),?_,?_⟩
  · rw [h0,Option.bind_some]
    exact read_word t u pc a m (by omega)
  intro w eq
  rw [hj' j hj,Option.bind_some,spill_word t x u v j hr,Reduce.word,eq]
  change some (.acc ⟨sharedBytes (block t) (src t x+4*idx) 4,
    .write .weak (w%2^32%2^32)⟩ : Ev Place) = _
  rw [Nat.mod_mod]

theorem position (h : Active D t) (hx : x ≠ .q) (hs : s < 2) (hj : j < 8) (hr : r < 4) :
    let idx := 4*(tid t%128)+512*j+r
    let y := Strips.keyCell x (Load.batch D t) (Load.pack D t) (pairX D t)
      (block t%2) (group t) s idx
    idx < 4096 ∧
    y.i%128 = 32*(warp t%4)+lane t ∧
    column t x s + (j*4+r) = (if x = .v then 128 else 384) + y.e ∧
    accumulator D.c y = dest D t x s + 4*idx := by
  intro idx y
  have bound : idx < 4096 := by unfold idx; omega
  refine ⟨bound,?_,?_,(target h hx hs bound).2.2.2⟩
  · simp only [y,Strips.keyCell,idx,warp,lane]
    omega
  simp only [column,y,Strips.keyCell,idx]
  omega

/-- Every component of a bulk source has one writer among the two
compute warpgroups for this strip. The same position is reused by
the next strip, after the group-read wait. -/
theorem owner (h : Active D t) (hw : 4 ≤ warp t ∧ warp t < 12)
    (x : Grad) {i : Nat} (hi : i < 4096) :
    ∃! q : S.Thread × Nat × Nat,
      Active D q.1 ∧ block q.1 = block t ∧ 4 ≤ warp q.1 ∧ warp q.1 < 12 ∧
      q.2.1 < 8 ∧ q.2.2 < 4 ∧
      offset q.1 x q.2.1 + 4*q.2.2 = src t x + 4*i := by
  obtain ⟨u,⟨hu,hb,hg,seat⟩,unique⟩ :=
    h.wg_seat (j:=i/4%128) (by omega)
  unfold warp at hw
  have eg : group u = group t := by rw [group_tid,group_tid,hg]
  refine ⟨(u,i/512,i%4),?_,?_⟩
  · change Active D u ∧ block u = block t ∧ 4 ≤ warp u ∧ warp u < 12 ∧
      i/512 < 8 ∧ i%4 < 4 ∧ offset u x (i/512) + 4*(i%4) = _
    refine ⟨hu,hb,by unfold warp; omega,by unfold warp; omega,by omega,by omega,?_⟩
    unfold offset src
    rw [eg,seat]
    omega
  rintro ⟨v,k,b⟩ ⟨hv,bl,lo,up,hk,hb',loc⟩
  change 4 ≤ tid v / 32 at lo
  change tid v / 32 < 12 at up
  change k < 8 at hk
  change b < 4 at hb'
  change offset v x k + 4*b = _ at loc
  unfold offset src at loc
  rw [group_tid,group_tid] at loc
  have same := unique v ⟨hv,bl,by omega,by omega⟩
  exact Prod.ext same (Prod.ext (by omega : k = i/512) (by omega : b = i%4))

end Lachesis.Backward.Main.Final
#print axioms Lachesis.Backward.Main.Final.Captured.transfer
#print axioms Lachesis.Backward.Main.Final.position
#print axioms Lachesis.Backward.Main.Final.owner
