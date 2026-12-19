import Proofs.FA4.Matrix.Timeline
import Proofs.FA4Clc.Matrix.PassO
import Proofs.FA4Clc.Matrix.Classify

/-!
# Conflicts at one cell

Pairs of accumulator accesses or transfers in the same lane use
the model's pipeline order. The remaining pairs use the publication
and release paths of the half containing the cell.
-/

namespace Lachesis.FA4Clc.Proof.Matrix

open Front Flow
open FA4 (Timeline Point Profile Thread)
open FA4.Matrix (LaneOp output)

variable {ℓ : KLaunch} {d : KDecoded} {w : Work ℓ}
  {runs : Thread ℓ → List (StepOut Loc)} {f : Profile ℓ runs}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t u : Thread ℓ} {p r : Point} {row col : Nat} {i e x q : E}
  (H : Execution w f tape G)

abbrev timeline (w : Work ℓ) (f : Profile ℓ runs)
    (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) : Timeline ℓ (Block w) E :=
  ⟨Block.phase,Block.g,Block.mul,Block.lane,Touch f G,Acc f G,Move f G,Feed f G⟩

theorem Touch.write (h : Touch f G t p i e) (hw : G.Writes e) :
    ∃ fp n, G.ev e = .unit i ⟨fp,.write .weak n⟩ := by
  rcases h.2 with ⟨_,_,_,ev⟩ | h'
  · simp [Exec.Writes,Exec.acc?,ev,Op.writes] at hw
  exact h'

include H

theorem Execution.handoffs : (timeline w f G).Handoffs w.home d f G where
  events := H.events
  edge t := Touch.edge t
  read t := Touch.reads_some t
  write t := Touch.write t
  product a := ⟨a.engine,a.piece,a.point,a.issue,a.operand.imp_right And.left⟩
  pack a := ⟨a.engine,a.piece,a.point,a.issue,a.operand,a.cols⟩
  transfer m := ⟨congrArg Fin.val m.cta,m.owner,m.point,m.issue,m.operand,m.cols⟩
  pv_qk := Block.pv_qk
  publish a m he hx ho hg hp := by
    have pub := m.published H a.engine
    rw [ho] at pub
    exact (pub.acc a he hg hp).base hx m.issue.1
  release {t u i q e x b b' j k o op row col} m a he hx ho hg hp := by
    obtain ⟨_,iss⟩ := a.issue
    cases o
    · exact (m.before_qk H he ho a hg hp).base hx iss.1
    exact (m.before_pv H he ho a hg hp).base hx iss.1
  supply m a he hx hg hp := (m.before_feed H he a hg hp).base hx a.issue.1
  reuse a m he hx ho hg hp := by
    have pub := m.published H a.engine
    rw [ho] at pub
    exact (pub.feed a he hg hp).base hx m.issue.1
  consume a m hw hx hg hp := (a.before_feed H hw m hg hp).base hx m.issue.1
  serial hx hy := H.serial hx hy
  classify tx lx := by
    obtain ⟨_,_,touch,-,-,b,hg,cell⟩ := H.cell (Touch.edge tx).2 lx
    exact ⟨_,_,_,b,touch,hg,cell⟩

theorem Execution.order (hi : G.issueOf e = some i) (hq : G.issueOf x = some q)
    (hl : G.In e (.cell w.home row col)) (hl' : G.In x (.cell w.home row col))
    (hwr : G.Writes e) (hne : e ≠ x) (hd : ¬G.SameUnit e x) :
    G.Cause e x ∨ G.Cause x e := by
  obtain ⟨t,p,hx,-⟩ := H.cell hi hl
  obtain ⟨u,r,hy,-⟩ := H.cell hq hl'
  exact H.handoffs.order hx hy hl hl' hwr hne hd

end Lachesis.FA4Clc.Proof.Matrix
