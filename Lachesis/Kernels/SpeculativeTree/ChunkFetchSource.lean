import Kernels.SpeculativeTree.ChunkSlotSource
import Kernels.SpeculativeTree.ChunkReached

/-! # The earlier publication has actually occurred on the producer -/
namespace Lachesis.SpeculativeTree.Fine
open Front Exec
variable {S : Launches} {n : Nat} {calls : Nat → Batch}
  {H : History S programs n calls} {P : Plans H} {t u : S.Thread} {e : H.E}
  {w : Cell} {i j k s v a : Nat} {op : Op Empty .thread} {fp : List Location}

theorem Cell.mapped {z : H.E}
    (ev : H.X.ev z = .own u (u,i) k (.acc ⟨w.fp t,op⟩)) : H.X.fp z = w.fp t := by
  rw [fp_own ev,Ev.fp]
  cases w <;> exact AllReduce.sharedBytes.mapped

theorem Cell.bits {l : Location} (H : History S programs n calls) (h : l ∈ w.fp t) :
    (H.X.space l).bits = 8 := by
  obtain ⟨_,_,rfl⟩ := Cell.part h
  rw [H.graph.space]
  simp only [Launches.prog,Option.bind_some,List.getElem?_eq_getElem t.1.isLt,Option.elim_some]
  rfl

theorem Cell.nonempty (t : S.Thread) (d : Cell) : d.fp t ≠ [] := by
  cases d <;> simp [Cell.fp,byte,FinalShared.bytes,AllReduce.sharedBytes]

theorem Before.produced (ok : Before P t (H.barIndex t i)) (ht : t.1.val%3 = 2)
    (ev : H.X.ev e = .own t (t,i) k (.acc ⟨fp,op⟩))
    (src : Put (calls (t.1.val/3)) t.2.1.val (P.atThread t ht).d.y s w v)
    (lt : s < H.barIndex t i) (tb : H.X.tcgen05 e = false := by simp [tcgen05, *]) :
    ∃ z, ∃ u : S.Thread, ∃ j, u.1 = t.1 ∧ u.2.1.val = t.2.1.val ∧
      H.X.ev z = .own u (u,j) 0 (.acc ⟨w.fp t,.write .weak v⟩) ∧
      H.barIndex u j = s ∧ ¬H.barAt u j := by
  obtain ⟨l,hl,get⟩ := src.placed (S:=S) (H.inputs t.1)
  let u := Chunk.member t l
  have hu : u.2.2.val = l := by
    have lim : l < S.launches[t.1].ℓ.nthreads := by
      rw [KLaunch.nthreads,(H.final_shape ht).2.1]
      exact hl
    simp only [u,Chunk.member,dite_eq_left lim]
  let Q := P.atThread u ht
  have hy (hz : u.2.2.val = 0) : Q.d.coarse.y = (P.atThread t ht).d.y :=
    (P.head (t:=u) ht hz).trans (P.uniform (t:=u) (u:=t) ht ht rfl rfl)
  obtain ⟨j,r,hr,wnd,idx,hit⟩ := get u rfl hu Q.d Q.fit hy
  obtain ⟨z,arr,ord,_⟩ := H.prior_arrival (t:=u) ev rfl rfl lt tb
  obtain ⟨p,_,hb,tag,_,ha⟩ := H.bar_arrival t arr
  have ph := tag.symm.trans ord
  have cut := ok (u:=u) ht rfl ha (ph.trans_lt lt) (.inl hb)
  obtain ⟨b,hj,m,pc,slot,te⟩ := wnd.before
  have eq := Q.sameSlot cut hb slot (ph.trans te.symm)
  have less : j < p := hj.trans_eq eq.symm
  have pos : ownAt H.runs u j 0 idx = some (.acc ⟨w.fp u,.write .weak v⟩) := by
    rw [ownAt,Q.fromRecords cut.le j r less hr]
    exact hit
  obtain ⟨z,hz⟩ := H.earlier ha (.inl less) pos
  obtain ⟨bar,no⟩ := Q.window (less.trans cut) wnd
  rw [Cell.eq (t:=u) (u:=t) rfl rfl] at hz
  exact ⟨z,u,j,rfl,rfl,hz,bar,no⟩

end Lachesis.SpeculativeTree.Fine
