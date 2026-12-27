import Kernels.SparseAttention.MemoryTensor

/-! # A writing record has a unique writer of a cell

For a tcgen05.st this uses the word offset within its vector. For
a product it is the unique write following the operand reads. -/

namespace Lachesis.SparseAttention.Memory
open Front

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
  {i z c h p w u I : Nat} {r : Rec} {tick : Option MbOp} {s : Cursor} {l : Loc}
  {runs : Thread k → List Rec} {x : Option AsyncOperand}

def Single (r : Rec) (l : Loc) : Prop :=
  ∃ n : Nat, ∀ (u j : Nat) (a : Access Loc Nat .unit),
    (r.unit[u]?).bind (·[j]?) = some a → l ∈ a.fp → a.op.writes = true → u = 0 ∧ j = n

private theorem product_slot {m : Mma} {f as bs ds p a} :
    Single (Layout.record m f as bs ds p a) l := by
  let reads := inputFP m.aTmem m.accumulate as bs ds
  refine ⟨reads.length,?_⟩
  rintro (_|u) j y at_ hit wr
  · simp only [Layout.record,List.getElem?_cons_zero,Option.bind_some,List.getElem?_append,
      List.length_map,List.length_zipIdx] at at_
    split at at_
    · rw [List.getElem?_map] at at_
      obtain ⟨⟨⟨_,_⟩,_⟩,_,rfl⟩ := Option.map_eq_some_iff.mp at_
      cases wr
    · have len := (List.getElem?_eq_some_iff.mp at_).1
      simp only [List.length_cons,List.length_nil] at len
      exact ⟨rfl,by unfold reads; omega⟩
  · simp [Layout.record] at at_

private theorem vector {pc a : Nat} {vs : List Nat}
    (ev : Effect none r (Tree.tcStore t pc a (Scale.cells t u) vs .done)) :
    Single r (.cell c h z) := by
  obtain ⟨_,_,_,_,rfl⟩ := ev
  refine ⟨z-32*u,?_⟩
  rintro (_|v) j y at_ hit wr
  · simp only [List.getElem?_cons_zero,Option.bind_some,List.getElem?_map] at at_
    obtain ⟨⟨loc,n⟩,hz,rfl⟩ := Option.map_eq_some_iff.mp at_
    have hc : (Scale.cells t u)[j]? = some loc := (List.getElem?_zip_eq_some.mp hz).1
    have hj : j < 32 := by
      have := (List.getElem?_eq_some_iff.mp hc).1
      simpa [Scale.cells] using this
    rw [Scale.cells,List.getElem?_map,List.getElem?_range hj,Option.map_some] at hc
    obtain rfl := Option.some.inj hc
    cases List.mem_singleton.mp hit
    exact ⟨rfl,by omega⟩
  · simp at at_

private theorem Matrix.single (site : Matrix t w p I s tick r)
    (hit : Piece r (.cell c h z) x true) : Single r (.cell c h z) := by
  cases site with
  | commit _ ev =>
    obtain ⟨_,_,_,_,rfl⟩ := ev
    simp [Piece,Access.signal,mb,smBytesAt,sm] at hit
  | load _ ev => exact (hit.noLoad ev).elim
  | copy _ ev =>
    obtain ⟨_,_,_,_,rfl⟩ := ev
    refine ⟨1,?_⟩
    rintro (_|u) (_|_|j) y h _ wr <;> simp at h
    all_goals subst y; first | exact ⟨rfl,rfl⟩ | cases wr
  | rotary _ _ ev | main _ _ _ ev | product _ _ _ ev =>
    obtain ⟨_,_,_,_,rfl⟩ := ev
    exact product_slot

private theorem Lane.single (site : Lane t w I s r)
    (hit : Piece r (.cell c h z) x true) : Single r (.cell c h z) := by
  cases site with
  | score _ _ ev | scaleIn _ _ _ ev | finalIn _ ev => cases (hit.tcRead ev).2.2
  | prob _ _ _ ev =>
    obtain ⟨_,_,_,_,rfl⟩ := ev
    simp [Piece] at hit
  | scaleOut _ _ _ _ ev => exact vector ev
  | finalOut _ _ _ _ _ ev =>
    obtain ⟨_,_,_,_,_,_,rfl⟩ := ev
    simp [Piece] at hit
  | send _ _ _ _ ev => exact (hit.noSend ev).elim

theorem Data.single (site : Data runs t s tick r) (hit : Piece r (.cell c h z) x true) :
    Single r (.cell c h z) := by
  rcases site with ⟨_,_,_,_,_,_,site⟩|⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,ev⟩|
    ⟨_,_,_,_,_,_,_,_,_,_,_,_,ev⟩|⟨_,_,_,_,_,_,site⟩
  · exact site.single hit
  · exact (hit.noGather ev).elim
  · exact (hit.noRotary ev).elim
  · exact site.single hit

end Lachesis.SparseAttention.Memory
#print axioms Lachesis.SparseAttention.Memory.Data.single
