import Proofs.FA4.Output.Reduction
import Proofs.FA4.Output.Lane
import Proofs.FA4.Output.Soft.Path

/-! # S read by a softmax lane -/

namespace Lachesis.FA4.Out

open Lachesis.Front Lachesis.FA4.Matrix
open Protocol (At)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {c j k n w : Nat} {p : Point} {b : Block ℓ c} {t : Thread ℓ} {r : StepOut Loc}
  {S : Nat → Nat}

/-- A single tensor read and its source, identified by the issuing
instructions of both events and the location in both footprints. -/
def ScoreRead (b : Block ℓ c) (t : Thread ℓ) (f : Profile ℓ runs)
    (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) (r : StepOut Loc) (j k w : Nat) : Prop :=
  let l := Loc.cell c (t.2.val%128) (128*b.g+(32*j+k))
  ∃ i e x v u q, (r.unit[0]?).bind (·[k]?) = some ⟨[l],.read .weak (.feed .tmem) v⟩ ∧
    G.ev e = .unit i ⟨[l],.read .weak (.feed .tmem) v⟩ ∧
    Touch f G t (b.lane .score j) i e ∧ Touch f G u (b.mul false 7) q x ∧
    G.Delivers x e 0 32 w

structure ScoreRow (d : KDecoded) (b : Block ℓ c) (t : Thread ℓ) (f : Profile ℓ runs)
    (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) (S : Nat → Nat) : Prop where
  read : ∀ j < 4, ∃ n r, (runs t)[n]? = some r ∧ f.pos t n = b.lane .score j ∧
    ∀ k < 32, ScoreRead b t f G r j k (S (32*j+k))
  dot : ∀ k < 128, scoreBits d b (t.2.val%128) k 8 = some (S k) ∧
    (Float.f32.ex false (S k)).fin = true ∧ |val Float.f32 (S k)| ≤ 8*2^36

theorem ScoreRow.words (h : ScoreRow d b t f G S) (hk : k < 128) :
    S k < 2^32 ∧ (Float.f32.ex false (S k)).fin = true := by
  obtain ⟨_,_,-,-,hr⟩ := h.read (k/32) (by omega)
  obtain ⟨_,_,_,_,_,_,-,-,-,-,hw⟩ := hr (k%32) (by omega)
  rw [Nat.div_add_mod] at hw
  exact ⟨hw.lt,(h.dot k hk).2.1⟩

theorem ScoreRow.inputs (h : ScoreRow d b t f G S) (H : History d f G) :
    Softmax.Scores b t f S := by
  intro j hj k hk n r hr hp
  obtain ⟨n',r',hr',hp',hs⟩ := h.read j hj
  obtain rfl := f.inj (List.getElem?_eq_some_iff.mp hr').1
    (List.getElem?_eq_some_iff.mp hr).1 (hp'.trans hp.symm)
  cases hr.symm.trans hr'
  obtain ⟨_,_,_,_,_,_,hb,he,-,-,hd⟩ := hs k hk
  exact ⟨_,_,hb,hd.operand H.matrix.admitted H.valid he⟩

namespace History

variable (H : History d f G)
include H

/-- Locate a read in the record that the lane's thread actually used. -/
theorem lane_read (hm : transferAt ℓ t p) (hld : laneStore p.pc = false) (hk : k < laneN p.pc)
    (hr : (runs t)[n]? = some r) (hp : f.pos t n = p) :
    let l := Loc.cell t.1 (t.2.val%128) (laneCol t.2 p.pc+k)
    ∃ i e v, (r.unit[0]?).bind (·[k]?) = some ⟨[l],.read .weak (.feed .tmem) v⟩ ∧
      G.ev e = .unit i ⟨[l],.read .weak (.feed .tmem) v⟩ ∧ Touch f G t p i e ∧
      G.asyncOp i = some .tcLd := by
  have hrec := H.matrix.matrix.record hr (.inr (hp.symm ▸ hm))
  rw [hp] at hrec
  rcases hrec with ⟨h,-⟩ | ⟨-,⟨_,_,_,ho⟩,u,hu,-,hv⟩
  · exact (hm.not_multiply h).elim
  specialize hv k hk
  simp only [hld,Bool.false_eq_true,↓reduceIte] at hv
  obtain ⟨v,hv⟩ := hv
  have hb : (r.unit[0]?).bind (·[k]?) = some
      ⟨[Loc.cell t.1 (t.2.val%128) (laneCol t.2 p.pc+k)],.read .weak (.feed .tmem) v⟩ := by
    rw [hu]
    exact hv
  have own : ownAt runs t n 0 0 = some (.issue .tcLd) := by
    rw [ownAt,hr,Option.bind_some,ho,hld]
    rfl
  obtain ⟨e,i,he,hi⟩ := H.matrix.events.unit_read hr hb own
  have iss : G.asyncOp i = some .tcLd := by simp [Exec.asyncOp,hi]
  refine ⟨i,e,v,hb,he,⟨⟨n,_,(List.getElem?_eq_some_iff.mp hr).1,hp,hi⟩,_,he,
    .inr ⟨hm,by simpa [laneIssue,hld] using iss,k,hk,?_⟩⟩,iss⟩
  simp only [hld,Bool.false_eq_true,↓reduceIte]
  exact ⟨v,rfl⟩

/-- A lane receives the result of the final QK piece in the low word
of exactly the unit access that feeds its load. -/
theorem score_read (hb : Matrix.Soft b t) (hj : j < 4) (hk : k < 32)
    (hr : (runs t)[n]? = some r) (hp : f.pos t n = b.lane .score j)
    (hw : AccWord f G b false 7 (t.2.val%128) (32*j+k) w) :
    ScoreRead b t f G r j k w := by
  obtain ⟨hm,-,hc,hn,hld⟩ := hb.score_layout hj
  obtain ⟨i,e,v,ub,he,te,iss⟩ := H.lane_read hm hld (by rwa [hn] : k < _) hr hp
  rw [hc,hb.cta,Nat.add_assoc] at ub he
  have mv : Move f G t i e b j .score (t.2.val%128) (128*b.g+(32*j+k)) := by
    refine ⟨hb.cta,rfl,⟨b.hz,b.hg,hb.group,hj⟩,hm,te.1,⟨te.edge.2,iss⟩,?_,?_⟩
    · simp [Exec.operand?,Exec.acc?,he,Op.operand?,LaneOp.write]
    · simp only [Lane.col,Lane.n,↓reduceIte]
      omega
  obtain ⟨x,u,q,hw',hx⟩ := (H.facts c).deliver (b:=b) (o:=false) (j:=7) hw (by omega) (.inr ⟨rfl,j,.score,rfl,mv⟩) te
    (by simp [Exec.Reads,Exec.acc?,he,Op.reads]) (pos := 0) (by rw [Exec.fp,he]; rfl)
  exact ⟨i,e,x,v,u,q,ub,he,te,hw',hx⟩

/-- Every S read occurs, and every one reads the same score row, formed
from launch inputs in the reverse key schedule. -/
theorem scores (hv : TileInputs ℓ d) (hb : Matrix.Soft b t) :
    ∃ S, ScoreRow d b t f G S := by
  obtain ⟨_,ht⟩ := H.matrix.engine hb.cta
  choose S hs using fun k => hv.score_finite b (t.2.val%128) k (by decide : 8 ≤ 8)
  refine ⟨S,?_,fun k _ => by simpa using hs k⟩
  intro j hj
  obtain ⟨hm,hp,-⟩ := hb.score_layout hj
  obtain ⟨n,hn,he⟩ := H.reached (H.matrix.matrix.required (.inr ⟨hm,.inl hp⟩))
  have hr := List.getElem?_eq_getElem hn
  refine ⟨n,_,hr,he,fun k hk => H.score_read hb hj hk hr he ?_⟩
  exact H.score_piece hv.toTileShape ht (Nat.mod_lt _ (by decide : 0 < 128))
    (by omega : 32*j+k < 128) (by decide : 7 < 8) (hs (32*j+k)).1

#print axioms lane_read
#print axioms score_read
#print axioms scores

end History
end Lachesis.FA4.Out
