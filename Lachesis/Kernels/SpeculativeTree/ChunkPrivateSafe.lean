import Kernels.SpeculativeTree.ChunkClassify
import Kernels.SpeculativeTree.ChunkWord
import Kernels.SpeculativeTree.ChunkCount
import Kernels.SpeculativeTree.ChunkSharedSafety
import Kernels.SpeculativeTree.ChunkReady

/-! # Safety outside global memory

A race needs a non-initial write, and a question about a source
needs a non-initial read. Either identifies the class of the byte.
The two synchronization objects are read only as objects. -/

namespace Lachesis.SpeculativeTree.History
open Front Exec
variable {S : Launches} {n : Nat} {calls : Nat → Batch} (H : History S programs n calls) {e : H.E}

theorem sync_access (t : S.Thread) (hl : H.X.In e ((S.prog.env t).bar 0)) (hi : ¬H.X.IsInit e) :
    H.X.Reads e ∧ H.X.obj e ∧ H.X.fp e = [(S.prog.env t).bar 0] := by
  obtain ⟨_,_,_,_,⟨_,ev⟩|⟨_,_,ev⟩⟩ := H.bar_events t hl hi
  · simp [Exec.Reads,obj,acc?,fp_own ev,ev,bar,Ev.fp,Op.reads,Op.obj,Upd.obj,Launches.byte_own]
  · simp [Exec.Reads,obj,acc?,fp_own ev,ev,bar,Ev.fp,Op.reads,Op.obj,Cond.obj,Launches.byte_own]

private theorem sync_safe (t : S.Thread) :
    ¬H.X.RaceAt ((S.prog.env t).bar 0) ∧ H.X.FedAt ((S.prog.env t).bar 0) := by
  constructor
  · rintro ⟨a,d,_,_,ha,hd,la,ld,_,ne,_⟩
    obtain ⟨_,oa,fa⟩ := H.sync_access t la ha
    obtain ⟨_,od,fd⟩ := H.sync_access t ld hd
    exact ne (.inr ⟨oa,od,by simp [SameFp,In,fa,fd]⟩)
  · intro a d _ ha no la
    exact (Bool.false_ne_true (no.symm.trans (H.sync_access t la ha).2.1)).elim

private theorem param_safe (κ : Fin S.launches.length) {p : Var} (hp : p ∈ S.launches[κ].d.params)
    (b : Nat) : ¬H.X.RaceAt (some κ.val,.byte p.name none b) ∧
      H.X.FedAt (some κ.val,.byte p.name none b) := by
  have hs := H.param_space κ hp b
  constructor
  · rintro ⟨a,d,w,_,na,_,ha,_⟩
    exact na (H.param_only hs w ha)
  intro a d _ _ _ _ wd hd
  obtain ⟨l,w,ev⟩ := H.param_only hs wd hd
  rw [In,Exec.fp,ev,List.mem_singleton] at hd
  subst l
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hp
  left
  rw [wv,ev,H.graph.initial_value ev,H.param_init κ (List.getElem?_eq_getElem hi)]
  exact ⟨_,rfl⟩

theorem private_safe (G : Chunk.Transfers H) (h : H.Ready)
    (final : ∀ κ : Nat, κ%3 = 2 → ∀ c nm b,
      ¬H.X.RaceAt (some κ,.byte nm (some (c,none)) b) ∧
        H.X.FedAt (some κ,.byte nm (some (c,none)) b))
    (l : Location) (ng : H.X.space l ≠ .global) : ¬H.X.RaceAt l ∧ H.X.FedAt l := by
  by_cases used : ∃ e, ¬H.X.IsInit e ∧ H.X.IsMemOp e ∧ H.X.In e l
  · obtain ⟨e,ni,mem,hit⟩ := used
    cases H.case_of ni mem hit with
    | heap => exact (ng (by rw [H.graph.space]; rfl)).elim
    | @param κ _ _ p => exact H.param_safe κ p _
    | shared _ k =>
      rcases k with k|k
      · exact Chunk.shared_safe (Chunk.ready G h _) k _ _ _
      · exact final _ k _ _ _
    | @sync t => rw [← History.bar (S := S) t]; exact H.sync_safe t
    | @meet κ => exact H.meet_safe κ _ _ _ _
  constructor
  · rintro ⟨e,_,w,_,n,_,h,_⟩
    exact used ⟨e,n,.inr w,h⟩
  · intro a d r n _ h
    exact (used ⟨a,n,.inl r,h⟩).elim

end Lachesis.SpeculativeTree.History
#print axioms Lachesis.SpeculativeTree.History.private_safe
