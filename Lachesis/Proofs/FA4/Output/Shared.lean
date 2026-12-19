import Proofs.FA4.Output.Ring
import Proofs.FA4.Output.Supply
import Proofs.FA4.Output.History
import Proofs.FA4.Output.Statement
import Proofs.Kit.Value.Tile

/-! # The sources of shared operands

Input memory is disjoint from all global writes. A byte in the input
ring is owned by one box in one phase, with a unique issuing lane.
Earlier fills precede that box. Later fills follow the consuming MMA.
-/

namespace Lachesis.FA4.Out.History

open Lachesis.Front Staging

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {l : Loc} {r w x i j : E} {p a u z : Nat} {b : Batch ℓ} {m : Matrix.Part}
  {t s : Thread ℓ} (H : History d f G)

include H

theorem stable : Stable d G := by
  intro r l i h hin hw hi'
  obtain ⟨_,_,rfl⟩ := h.heap hin
  have init : G.IsInit i := by
    by_contra hn
    have huse : Global.Touch d f G i := H.book.uses H.matrix.events hn hi'
    obtain rfl := Global.Touch.no_race H.matrix H.staging H.book.input.contract huse (.input h) hi' hin hw
    exact h.no_write hw
  exact ⟨init,h.initial H.matrix H.book.input.contract hin init hi'⟩

private theorem same_box (h : Fill d f G t b u i w) (h' : Fill d f G t b u j x)
    (hl : G.In w l) (hl' : G.In x l) : w = x := by
  obtain rfl := h.single H.matrix H.staging h'.payload.point
  obtain ⟨m,r₀,hg,hp,hrec⟩ := H.staging.at_point h.occurs h.payload.point.reached
  change LoadBox ℓ d t.1 b.src.idx (b.base+16384*u) b.full r₀ at hrec
  exact box_unique H.matrix.events hg hp hrec h.payload.point h.payload.issue.1 h'.payload.issue.1
    ⟨h.writes,h.no_read⟩ ⟨h'.writes,h'.no_read⟩ hl hl'

/-- The write seen by an operand is the fill of its batch, including
the case where that byte was clipped and the fill wrote a zero. -/
theorem stage_rf (h : Fill d f G t b u i w) (h' : Consume f G s b m z j r)
    (hw : G.In w l) (hr : G.In r l) (hread : G.Reads r) : G.rf w l r := by
  refine ring_rf (F:=Fill d f G) (base:=Batch.base) (load:=Batch.load)
    (phase:=Batch.phase) (empty:=Batch.empty) (full:=Batch.full) H.matrix.admitted
    (fun h => ⟨h.winner,h.loader,h.range,h.inside,h.payload,h.writes⟩)
    (fun lo hi lo' hi' => (Batch.overlap lo hi lo' hi').2)
    h (fun h₁ hx => H.same_box h h₁ hw hx) ⟨_,h'.payload.issue.1⟩ h'.read h'.inside ?_
    (fun hc => h.before_mma H.matrix H.staging h' hc rfl le_rfl)
    (fun hf hc => hf.before_fill H.matrix H.staging h hc)
    (fun hf hc => h'.before_fill H.matrix hf hc) hw hr hread
  intro x wx hx hn
  have use : Touch d f G x := by
    have hh := H.book.uses H.matrix.events hn hx
    obtain ⟨n,hlo,_,rfl⟩ := h.range _ hw
    have := b.bounds
    simp only [shared,Cut.Uses] at hh
    split_ifs at hh <;> first | exact hh | omega
  cases use with
  | consume h₁ => exact (h₁.read wx).elim
  | drain h₁ => exact (h₁.read wx).elim
  | write h₁ =>
    obtain ⟨-,n,hlo,-,-,hhi⟩ := h.range.meet h₁.range hw hx
    have := b.bounds
    have := h₁.half
    unfold oBase at hhi
    omega
  | fill h₁ => exact ⟨_,_,_,_,h₁⟩

#print axioms stable
#print axioms stage_rf

end Lachesis.FA4.Out.History
