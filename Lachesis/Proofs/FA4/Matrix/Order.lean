import Proofs.FA4.Matrix.Timeline
import Proofs.FA4.Matrix.PassO

/-!
# Ordering conflicting Tensor Memory accesses

At a fixed cell and on the issuing thread, PTX pipelines operations on the same accumulator, and also a P read before a later S write. In a single lane PTX pipelines any pair with a store. The remaining cases use the publication and release paths of the half-tile.
-/

namespace Lachesis.FA4.Matrix

open Lachesis.Front

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)} {f : Profile ℓ runs}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t u : Thread ℓ} {p r : Point} {c row col : Nat} {i e x q : E}
  (H : Execution d f G)

abbrev timeline (f : Profile ℓ runs) (G : Exec (ids (Thread ℓ) Nat Nat Loc) E)
    (c : Nat) : Timeline ℓ (Block ℓ c) E :=
  ⟨Block.phase,Block.g,Block.mul,Block.lane,Touch f G,Acc f G,Move f G,Feed f G⟩

theorem Touch.write (h : Touch f G t p i e) (hw : G.Writes e) :
    ∃ fp n, G.ev e = .unit i ⟨fp,.write .weak n⟩ := by
  obtain ⟨a,he,h⟩ := h.2
  rcases h with ⟨-,-,⟨_,_,_,-,rfl⟩ | ⟨_,rfl⟩⟩ | ⟨-,-,_, -, h⟩
  · simp [Exec.Writes,Exec.acc?,he,Op.writes] at hw
  · exact ⟨_,_,he⟩
  · split at h <;> obtain ⟨_,rfl⟩ := h
    · exact ⟨_,_,he⟩
    · simp [Exec.Writes,Exec.acc?,he,Op.writes] at hw

include H

theorem Execution.handoffs (c : Nat) : (timeline f G c).Handoffs c d f G where
  events := H.events
  edge tw := Touch.edge tw
  read tw := Touch.reads_some tw
  write tw := Touch.write tw
  product a := ⟨a.engine,a.piece,a.point,a.issue,a.operand.imp_right And.left⟩
  pack a := ⟨a.engine,a.piece,a.point,a.issue,a.operand,a.cols⟩
  transfer m := ⟨m.cta,m.owner,m.point,m.issue,m.operand,m.cols⟩
  pv_qk := Block.pv_qk
  publish a m hw hx ho hg hp := by
    have pub := m.published H a.engine
    rw [ho] at pub
    exact (pub.acc a hw hg hp).base hx m.issue.1
  release {t u i q w x b b' j k o op row col} m a hw hx ho hg hp := by
    obtain ⟨_,iss⟩ := a.issue
    cases o
    · exact (m.before_qk H hw ho a hg hp).base hx iss.1
    exact (m.before_pv H hw ho a hg hp).base hx iss.1
  supply m a hw hx hg hp := (m.before_feed H hw a hg hp).base hx a.issue.1
  reuse a m hw hx ho hg hp := by
    have pub := m.published H a.engine
    rw [ho] at pub
    exact (pub.feed a hw hg hp).base hx m.issue.1
  consume a m hw hx hg hp := (a.before_feed H hw m hg hp).base hx m.issue.1
  serial hx hy := H.serial hx hy
  classify tx lx := by
    obtain ⟨-,-,b,hg,a⟩ := Touch.cell tx lx
    exact ⟨_,_,_,b,tx,hg,a⟩

theorem Touch.order (hx : Touch f G t p i e) (hy : Touch f G u r q x)
    (hl : G.In e (.cell c row col)) (hl' : G.In x (.cell c row col))
    (hwr : G.Writes e) (hne : e ≠ x) (hd : ¬G.SameUnit e x) :
    G.Cause e x ∨ G.Cause x e := by
  exact (H.handoffs c).order hx hy hl hl' hwr hne hd

end Lachesis.FA4.Matrix
