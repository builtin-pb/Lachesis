import Proofs.FA4.Allocator.Cells
import Proofs.Kit.Warp.Protect

/-! # Safety at the allocator, shared address and Tensor Memory cells -/

namespace Lachesis.FA4.Allocator.Context

open Lachesis.Front

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  (H : Context d f G)

include H

theorem protect_word (hn : ∀ t, ((ℓ.prog d).env t).NoCancel) (c : Nat) :
    G.Protected (.alloc c) ((ℓ.prog d).Complete runs) :=
  .resource (by rw [H.events.space]; rfl)
    (fun _ hi hl => (H.update hi hl).modifies.2)
    (fun _ _ hi hj hl hl' => (H.update hi hl).atomic (H.update hj hl'))
    (fun hi hl => H.word_defined (H.update hi hl))
    (fun hc _ _ hi hl => H.word_last hc hn (H.update hi hl))

theorem protect_base {c : Nat} {l : Loc} (hl : l ∈ FA4.slot c) :
    G.Protected l ((ℓ.prog d).Complete runs) := by
  refine ⟨fun hn hw _ hi hj ha hb _ => .inr (.inl (H.base_order hl hn hw hi hj ha hb)),H.base_fed hl,
    fun _ _ hi _ ha => H.base_defined hl hi ha,?_,?_,?_,fun _ _ _ hw _ ha _ => (H.base_write hl hw ha).2⟩
  · intro a b hco _ ho _ _ ha _
    have hw := (H.admitted.wf.co_wf _ _ hco).1
    exact Bool.false_ne_true ((H.base_write hl hw ha).1.symm.trans ho)
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp hl
    intros; rw [H.events.space]; exact fun h => nomatch h
  · intro _ _ remote
    exact (remote.2.2.2 (H.base_local hl remote.not_init remote.2.1)).elim

theorem protect_cell (M : Matrix.Execution d f G) (c row col : Nat) :
    G.Protected (.cell c row col) ((ℓ.prog d).Complete runs) := by
  refine ⟨fun hn hw _ hi hj ha hb hu => .inr (H.cell_order M hn hw hi hj ha hb hu),
    H.cell_fed M,fun hf _ hi _ ha => H.cell_defined M hf hi ha,?_,?_,?_,
    fun _ _ _ hw hi ha _ => H.cell_owed M hw hi ha⟩
  · intro a b hco hn ho hw _ ha hb
    obtain ⟨x,hx,hx'⟩ := H.cell_reuse M hco ha hb ho hw
    exact hn x hx hx'
  · intros; rw [H.events.space]; exact fun h => nomatch h
  · intro _ _ remote
    exact (remote.2.2.2 (H.cell_local remote.not_init remote.2.1)).elim

end Lachesis.FA4.Allocator.Context
