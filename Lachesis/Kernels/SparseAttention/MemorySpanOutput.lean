import Kernels.SparseAttention.MemorySpanStep

/-! # The final PV wait remains the current mark throughout output -/

namespace Lachesis.SparseAttention.Output
open Front Memory

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {i j m n r s a off : Nat} {op : MbOp} {xs : List Tree.Item} {pos : Nat → Nat}
    {live : Bool} {acc vs : Nat → Nat}

private theorem Batch.clear (b : Batch t r s j a m off live xs acc vs)
    (lo : off ≤ i) (hi : i < off + period t live + extra j) : ClearAt xs i := by
  by_cases before : i < off + loads live
  · have yes : live = true := by cases live <;> simp [loads] at before ⊢;omega
    rw [yes] at before
    unfold loads at before
    simp only [↓reduceIte] at before
    rcases (show i = off ∨ i = off+1 by omega) with rfl|rfl
    · obtain ⟨x,hx,obs,_⟩ := b.load yes
      refine ⟨x,hx,?_⟩
      have head : x.recd.own[0]? = some [.issue .tcLd] := by rw [obs.effect];rfl
      intro c a tag
      generalize x.recd = y at head tag
      cases tag <;> simp [Shield.waitRec,Shield.arriveRec,tileRec,Shield.askRec] at head
    · exact ClearAt.meet (b.ready yes)
  by_cases data : i < off + loads live + 8
  · let v := i - (off + loads live)
    obtain ⟨x,hx,_,eq⟩ := b.write v (by unfold v;omega)
    rw [show off+loads live+v=i by unfold v;omega] at hx
    refine ⟨x,hx,?_⟩
    rw [eq]
    intro c a tag
    have head : (vectorRecord t s j v (vs v)).own[0]? =
        some [.acc ⟨smBytesAt t.1 (dest s t.2 j v) 16,.write .weak (vs v)⟩] := rfl
    generalize vectorRecord t s j v (vs v) = y at head tag
    cases tag <;> simp [Shield.waitRec,Shield.arriveRec,tileRec,Shield.askRec] at head
  by_cases eq : i = off + loads live + 8
  · exact eq.symm ▸ ClearAt.fence b.proxy
  by_cases early : i < off + loads live + 9 + extra j
  · have last : j = 3 := by unfold extra at early; split at early <;> omega
    rw [extra,ite_eq_left last] at early
    rw [show i=off+loads live+9 by omega]
    exact ClearAt.fence (b.before last)
  by_cases atSync : i = off + loads live + 9 + extra j
  · rw [atSync]
    exact ClearAt.meet b.sync
  unfold period elects sends at hi
  have hw : wp t < 2 := by
    by_contra bad
    rw [ite_eq_right bad,ite_eq_right (not_and_of_not_left _ bad)] at hi
    omega
  rw [ite_eq_left hw] at hi
  by_cases election : i = off + loads live + 10 + extra j
  · rw [election]
    exact ClearAt.meet (b.elect hw)
  have yes : elected t := by (split at hi <;> simp_all);omega
  rw [ite_eq_left (And.intro hw yes)] at hi
  rw [show i = off+loads live+11+extra j by omega]
  obtain ⟨x,hx,obs,_⟩ := b.send hw yes
  refine ⟨_,hx,?_⟩
  have head : x.recd.own[0]? = some [.issue .bulkGroup] := by rw [obs.effect];rfl
  intro c a tag
  generalize x.recd = y at head tag
  cases tag <;> simp [Shield.waitRec,Shield.arriveRec,tileRec,Shield.askRec] at head

theorem Sites.noTick {acc vs : Nat → Nat → Nat}
    (clock : Bank.Clock H) (sites : Sites t r s a m live xs acc vs)
    (placed : Tree.Positions (H.runs t) xs pos)
    (lo : pos 0 < i) (hi : i < pos (4+4*period t live)) (tick : H.AtTick t i op) :
    False := by
  obtain ⟨_,hx,_⟩ := sites.commit
  refine ClearAt.excludes clock placed lo hi (List.getElem?_eq_some_iff.mp hx).1 ?_ tick
  intro u low high
  by_cases start : u < 3
  · rcases (show u = 1 ∨ u = 2 by omega) with rfl|rfl
    · exact ClearAt.fence sites.proxy
    · exact ClearAt.fence sites.after
  by_cases first : u < 3 + period t live
  · exact (sites.batches 0 (by decide)).clear (by omega) (by omega)
  by_cases second : u < 3 + 2*period t live
  · exact (sites.batches 1 (by decide)).clear (by omega) (by omega)
  by_cases third : u < 3 + 3*period t live
  · exact (sites.batches 2 (by decide)).clear (by omega) (by omega)
  exact (sites.batches 3 (by decide)).clear (by omega) (by rw [show extra 3 = 1 by rfl];omega)

end Lachesis.SparseAttention.Output
#print axioms Lachesis.SparseAttention.Output.Sites.noTick
