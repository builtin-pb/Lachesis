import Kernels.FA4Backward.Main.LoadReadRaw

/-! # Receipts for the completion of an ordinary or tiled copy -/

namespace Lachesis.Backward.Main
open Front Setup Exec

set_option maxRecDepth 16000
set_option maxHeartbeats 1400000

variable {S : Launches} {D : Setup S} {t : S.Thread} {H : History S}
  {pos : S.Thread → Nat → Nat} {e : H.E} {j c p k n : Nat}
  {arr : Word → Nat → Nat → H.E → Prop} {wait : Word → Nat → H.E → Prop}
  {ls ld lf : List Place} {v y : Val}

theorem AtIssue.tile (ev : AtIssue H t n e)
    (hr : (H.runs t)[n]? = some (tileRec ls ld (sharedBytes c p 8) lf k v y))
    (barrier : H.X.obj e ∨ H.X.blocks e) :
    ∃ o, H.X.ev o = .own t (t,n) 0 (.issue .bulkMb) ∧
      H.X.ev e = .unit o (.signal (sharedBytes c p 8) (.mb 0 (-k)) y) := by
  rcases ev.raw hr with ⟨s,m,x,hit,own⟩ | ⟨o,u,m,x,b,op,atU,own,hit,unit,name,map⟩
  · cases s <;> cases m <;> simp [tileRec] at hit
    subst x
    simp [obj,blocks,acc?,own] at barrier
  cases u with
  | succ u => simp [tileRec] at atU
  | zero =>
    simp [tileRec] at atU
    subst x
    refine ⟨o,own,?_⟩
    simp only [tileRec,List.getElem?_cons_zero,Option.bind_some,List.cons_append,
      List.nil_append] at hit
    rcases m with _|_|_|_|m
    · obtain rfl := Option.some.inj hit
      cases op <;> simp [Op.mapR] at map
      obtain ⟨rfl,rfl,rfl⟩ := map
      simp [obj,blocks,acc?,unit,Op.obj,Op.blocks] at barrier
    · obtain rfl := Option.some.inj hit
      cases op <;> simp [Op.mapR] at map
      simp [obj,blocks,acc?,unit,Op.obj,Op.blocks] at barrier
    · obtain rfl := Option.some.inj hit
      cases op <;> simp [Op.mapR,Access.signal] at map
      obtain ⟨rfl,rfl,rfl,rfl⟩ := map
      exact unit
    · by_cases empty : lf.isEmpty = true
      · simp [empty] at hit
      simp [empty] at hit
      subst b
      cases op <;> simp [Op.mapR] at map
      simp [obj,blocks,acc?,unit,Op.obj,Op.blocks] at barrier
    by_cases empty : lf.isEmpty = true <;> simp [empty] at hit

theorem Receipt.tile (h : Active D t) (anchor : c-c%2 = block t-block t%2)
    (later : (Cluster.pair D pos t 0).wait < pos t j)
    (hr : (H.runs t)[pos t j]? = some (tileRec ls ld (sharedBytes c p 8) lf k v y))
    (atEvent : AtIssue H t (pos t j) e)
    (barrier : H.X.obj e ∨ H.X.blocks e)
    (label : ∀ o, H.X.ev o = .own t (t,pos t j) 0 (.issue .bulkMb) →
      H.X.ev e = .unit o (.signal (sharedBytes c p 8) (.mb 0 (-k)) y) →
      ∃ i r, arr (.mb c p) i r e) :
    Receipt D H pos t j e c p arr wait := by
  obtain ⟨o,own,ev⟩ := atEvent.tile hr barrier
  have placed : H.X.ctaOf e = (1,c) := by
    refine (Load.shared_unit D own ev ?_ ?_).1
    · intro l hl
      obtain ⟨i,_,rfl⟩ := mem_sharedBytes.mp hl
      exact ⟨p+i,rfl⟩
    exact List.ne_nil_of_mem (List.mem_of_getElem? (sharedBytes_get (c:=c) (p:=p)
      (show 0 < 8 by decide)))
  refine ⟨h,anchor,(fp_unit ev).trans (Reduction.shared_map S _ _ 8),
    by rw [Exec.obj,Exec.acc?,ev]; rfl,by rw [Reads,acc?,ev]; rfl,
    .inr (by rw [scope?,acc?,ev]; rfl),.inl placed,
    ⟨_,_,_,own,.inr (by rw [issueOf,ev]),later,?_⟩,
    fun _ => by rw [Writes,acc?,ev]; rfl,fun _ => label o own ev,?_⟩
  · simp [tcgen05,own,AsyncOp.tcgen05,AsyncOp.committed]
  simp [blocks,acc?,ev,Access.signal,Op.blocks]

end Lachesis.Backward.Main
#print axioms Lachesis.Backward.Main.Receipt.tile
