import Kernels.FA4Backward.Main.HandleTailForms
import Kernels.FA4Backward.Main.BasicAvoid

/-! # A complete census for warp twelve, before trusting register 654

The actual word read by the issuer can influence a single instruction
at the end of the warp's path. The portion preceding it is replayed
with the register set to zero, without changing any other operand,
offer, record, or answer. Deallocation itself and the remaining exit
path were checked on the actual state. Neither can reach the protected
bytes, even on a thread that executes past an error. -/

namespace Lachesis.Backward.Main.Handle
open Front Setup Script Warp Lachesis.Flow
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000

variable {S : Launches} {D : Setup S} {H : History S} {t : S.Thread}
  {f : S.Thread → List Act} {finish : S.Thread → List Record → Prop}
  {r : Record} {i : Nat}

namespace Tail

private def rest (D : Setup S) (t : S.Thread) : List Act :=
  Issuer.leg D t ++ Issuer.close t ++ [fixed exitRecord]

private theorem restrict (h : Active D t) (a : Act) (ha : a ∈ rest D t) :
    Outside t a ∨ a = .barrier t 1596 5 416 true := by
  rcases List.mem_append.mp ha with earlier|endAt
  · rcases List.mem_append.mp earlier with mem|near
    · exact .inl ((Issuer.leg_basic h _ mem).outside h)
    simp only [Issuer.close,List.mem_cons,List.not_mem_nil,or_false] at near
    rcases near with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact .inl relinquish
    · exact .inr rfl
    · exact .inl fence_outside
    · exact .inl fence_outside
    · exact .inl broadcast_outside
    · exact .inl (signal_outside (by decide))
    · exact .inl (poll_outside (by decide))
    · exact .inl fence_outside
    exact .inl dealloc
  obtain rfl := List.mem_singleton.mp endAt
  exact .inl exit_outside

private theorem absent (h : Active D t) : Act.handle ∉ rest D t := by
  intro ha
  rcases restrict h .handle ha with outside|impossible
  · have avoid := outside 0 (handleRead t (.num 0)) ⟨_,rfl⟩
    have hit : (some 1,FA4Causal.sm (block t) 288) ∈ sharedBytes (block t) 288 4 :=
      mem_sharedBytes.mpr ⟨0,by decide,rfl⟩
    let ev : Ev Place := .acc ⟨sharedBytes (block t) 288 4,.read .weak .ret (.num 0)⟩
    exact avoid.1 [ev] (List.mem_singleton_self _) ev (List.mem_singleton_self _) _ hit
        ⟨block t,.inl hit⟩
  cases impossible

private theorem seq
    (spec : ∀ u : S.Thread, Active D u → warp u = 12 →
      f u = prologue D u ++ firstAction u :: Issuer.program D u)
    (h : Active D t) (hw : warp t = 12) :
    f t = front D t ++ .handle :: rest D t := by
  rw [spec t h hw]
  simp only [Issuer.program,Issuer.start,rest,front,granted,List.append_assoc,
    List.cons_append,List.nil_append]

end Tail

/-- Census on a present record of warp twelve. At the handle load
itself we obtain the prefix in order, including successful barrier
and allocation. No return value is assumed at that load. -/
theorem Paths.issuer_record (P : Paths D f finish)
    (spec : ∀ u : S.Thread, Active D u → warp u = 12 →
      f u = prologue D u ++ firstAction u :: Issuer.program D u)
    (ok : H.Sound) (h : Active D t) (hw : warp t = 12)
    (hr : (H.runs t)[i]? = some r) (pe : H.Present t i) :
    Quiet t r ∨ (∃ a ∈ prologue D t ++ [firstAction t], ∃ m, shape t a m r) ∨
    (∃ m, shape t (.alloc t) m r) ∨
    ((∃ pc m, shape t (.barrier t pc 5 416 true) m r) ∧ ∃ j < i, Grant H t j) ∨
    Cut D H t i ∨ Avoid r := by
  obtain ⟨pos,mono,log⟩ := P.logged ok h
  rcases log hr pe with quiet|tag|⟨n,lt,c,hc⟩
  · exact .inl quiet
  · apply Or.inr
    rcases P.site h hw mono hr tag with before|alloc|⟨bar,prior⟩|cut
    · exact .inl before
    · exact .inr (.inl alloc)
    · exact .inr (.inr (.inl ⟨⟨762,bar⟩,prior⟩))
    exact .inr (.inr (.inr (.inl cut)))
  have found := Tail.found P ok h
    (fun v hv w => ⟨_,Tail.seq spec hv w,Tail.absent hv⟩) (Tail.seq spec h hw)
    (Tail.absent h) lt c hc hr pe
  rcases found.belongs with quiet|⟨a,ha,m,hs⟩|safe
  · exact .inl quiet
  · apply Or.inr
    apply Or.inr
    apply Or.inr
    rcases Tail.restrict h a ha with outside|rfl
    · exact .inr (.inr (outside m r hs))
    obtain ⟨j,k,jk,kn,prior,_⟩ := c.grant
    exact .inl ⟨⟨1596,m,hs⟩,j,jk.trans (kn.trans lt),prior⟩
  exact .inr (.inr (.inr (.inr (.inr safe))))

end Lachesis.Backward.Main.Handle
#print axioms Lachesis.Backward.Main.Handle.Paths.issuer_record
