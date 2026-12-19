import Proofs.FA4Clc.Output.History
import Proofs.FA4.Output.Ring

/-! # The elected loader and the batch of the consuming product -/

namespace Lachesis.FA4Clc.Proof.TileRun

open Front Flow Flow.Barriers Exec.Protocol
open FA4 (Thread Profile)

variable {ℓ : KLaunch} {d : KDecoded} {w : Work ℓ} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {l : Loc} {r y x i j : E} {u k : Nat} {b : Input.Batch w} {m : Block w}
  {t s : Thread ℓ} {o : Bool} (H : TileRun w f tape G)

open Input
open FA4.Out (box_unique ring_rf)
include H

theorem stage_rf (h : Fill d f G t b u i y) (h' : Consume f G s b m o k j r)
    (hy : G.In y l) (hr : G.In r l) (hread : G.Reads r) : G.rf y l r := by
  refine ring_rf (F:=Fill d f G) (base:=Batch.base) (load:=Batch.load)
    (phase:=Batch.phase) (empty:=Batch.empty) (full:=Batch.full) H.matrix.admitted
    (fun a => ⟨a.winner,a.loader,a.range,a.inside,a.payload,a.writes⟩)
    Batch.overlap h ?_ ⟨_,h'.payload.issue.1⟩ h'.read h'.inside ?_
    (fun _ => h.before_mma H.stats.input h' rfl le_rfl)
    (fun hf _ => hf.before_fill H.stats.input h)
    (fun hf _ => h'.before_fill H.stats.input hf) hy hr hread
  · intro j x a hx
    obtain rfl := h.single H.stats.input a.payload.point
    obtain ⟨g,checked⟩ := H.checked
    obtain ⟨n,r₀,hg,hp,idx,_,off,hrec⟩ := H.stats.input.at_load H.decode H.contract checked H.run
      h.home h.loader h.winner h.box h.payload.point.reached
    exact box_unique H.matrix.events hg hp hrec h.payload.point h.payload.issue.1 a.payload.issue.1
      ⟨h.writes,h.no_read⟩ ⟨a.writes,a.no_read⟩ hy hx
  intro x wx hx hn
  obtain ⟨n,lo,_,rfl⟩ := h.range _ hy
  rw [h.home] at hx
  have hb := b.bounds
  have use := H.uses (by omega) (.inr (by omega)) hn (.inr wx) hx
  rw [LocalUse,ite_eq_right (by omega),ite_eq_right (by omega)] at use
  cases use with
  | consume a => exact (a.read wx).elim
  | fill a => exact ⟨_,_,_,_,a⟩

#print axioms stage_rf
end Lachesis.FA4Clc.Proof.TileRun
