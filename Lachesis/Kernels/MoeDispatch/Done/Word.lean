import Kernels.MoeDispatch.Done.Index
import Proofs.Kit.Cut
import Kernels.MoeDispatch.Launch.Writer
import Kernels.MoeDispatch.Done.Counter
import Kernels.MoeDispatch.Launch.Delivered
import Kernels.MoeDispatch.Launch.Lanes
import Kernels.MoeDispatch.Prepare.Access

/-! # One rank-local counter, through all calls -/

namespace Lachesis.Dispatch
open Front Exec Exchange Classical

variable {S : Launches} {C : Calls} {H : History S C} {D : H.Sends}

structure CounterWord (H : History S C) (r o : Nat) (w : Wr) : Prop where
  rank : r < 8
  layout : o = At.done ∨ ∃ q < 8, o = At.sent q
  plans : ∀ t : S.Thread, t.1.val/8%6 = 0 → ∃ P : H.Prefix t (fun _ => True), P.Aligned
  writes : ∀ {b}, b < 4 → ∀ ⦃e⦄, H.X.Writes e → ¬H.X.IsInit e → H.X.In e (byte r (o+b)) →
    (∃ j, Reset H j r o e) ∨ ∃ j, Increment H j r o w e

variable {j r o q : Nat} {w : Wr} {e : H.E}

theorem History.Sends.Counter.sentWord (B : D.Counter) (hr : r < 8) (hq : q < 8) :
    CounterWord H r (At.sent q) .relaxed :=
  ⟨hr,.inr ⟨q,hq,rfl⟩,B.plans,B.sent hr hq⟩

noncomputable def adds (H : History S C) (j r o : Nat) (w : Wr) : Finset H.E :=
  H.graph.finite_noninitial.toFinset.filter (Increment H j r o w)

theorem mem_adds : e ∈ adds H j r o w ↔ Increment H j r o w e := by
  refine ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨?_,h⟩⟩
  obtain ⟨_,_,_,_,_,ev⟩ := h
  exact H.graph.finite_noninitial.mem_toFinset.mpr (not_init_own ev)

noncomputable def ticket (H : History S C) (j r o : Nat) (w : Wr) (e : H.E) : Nat :=
  ((adds H j r o w).filter (H.X.co · e)).card

theorem Increment.ticket_lt (h : Increment H j r o w e) :
    ticket H j r o w e < (adds H j r o w).card :=
  CountedFp.card_lt H.ok (mem_adds.mpr h)

theorem Increment.facts (h : Increment H j r o w e) (hr : r < 8) :
    H.X.Reads e ∧ H.X.Writes e ∧ H.X.fp e = globalBytes r o 4 ∧ ¬H.X.IsInit e := by
  obtain ⟨t,_,_,_,_,ev⟩ := h
  exact ⟨by simp [Reads,acc?,ev,Op.reads],by simp [Writes,acc?,ev,Op.writes],
    H.heap_own ev (H.buffers_at t.1 hr).memory,not_init_own ev⟩

theorem Increment.strong {f : H.E} (a : Increment H j r o w e) (b : Increment H j r o w f) :
    H.X.MorallyStrong e f := by
  obtain ⟨t,i,v,it,_,he⟩ := a
  obtain ⟨u,k,x,iu,_,hf⟩ := b
  have dev : H.X.deviceOf e = H.X.deviceOf f := by
    rw [H.own_device he,H.own_device hf,it,iu]
  rw [it] at he
  rw [iu] at hf
  exact MorallyStrong.of_acc he hf
    (.inr ⟨by simp [ScopeIncludes,scope?,acc?,he,Op.scope?,dev],
      by simp [ScopeIncludes,scope?,acc?,hf,Op.scope?,dev]⟩)
    (by simp) (by simp)

end Lachesis.Dispatch
