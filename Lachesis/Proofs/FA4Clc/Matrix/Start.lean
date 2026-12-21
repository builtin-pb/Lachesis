import Proofs.FA4Clc.Matrix.Classify
import Proofs.FA4Clc.Matrix.Links
import Proofs.FA4Clc.Matrix.Sequence

/-!
# Entering the Tensor Memory interval

The allocating lane contributes to barrier 2 after the grant.
Every role crosses that barrier, then an after-fence on the path
to each matrix issue.
-/

namespace Lachesis.FA4Clc.Proof.Matrix

open Front Flow
open FA4 (Point Profile Thread prior_reached)
open FA4.Protocol (At)
open FA4.Matrix (LaneOp)

variable {ℓ : KLaunch} {d : KDecoded} {w : Work ℓ} {b : Block w}
  {runs : Thread ℓ → List (StepOut Loc)} {f : Profile ℓ runs}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t : Thread ℓ} {i e : E} {j row col : Nat} {op : LaneOp}

private theorem Move.entry (h : Move f G t i e b j op row col) :
    ∃ pc q, Site w f t ⟨0,0,pc⟩ (.bar 2 416 true 0 t.2.val) ∧ Mark w f t q .after ∧
      0 < q.outer ∧ q < b.lane op j := by
  by_cases ho : op.output = false
  · have ht := h.soft ho
    have small : t.2.val < 256 := by have := ht.group; have := b.hg; omega
    exact ⟨_,_,.softIn ht.home small,.score b ht.group,Nat.succ_pos _,b.afterS_lane j ho⟩
  have ht := h.correction (by simp_all)
  by_cases hd : op = .drain
  · subst op
    exact ⟨_,_,.correctionIn ht.home ht.group,.drain b h.valid h.point.reached,
      Nat.succ_pos _,b.afterO_lane j h.valid.2.2.2.2⟩
  have arm : op = .rescaleLd ∨ op = .rescaleSt := by cases op <;> simp_all [LaneOp.output]
  exact ⟨_,b.afterRescale,.correctionIn ht.home ht.group,.rescale b h.valid arm h.point.reached
    (by simp),Nat.succ_pos _,b.afterRescale_lane j arm⟩

theorem Execution.start (H : Execution w f tape G)
    (iss : G.issueOf e = some i) (hl : G.In e (.cell w.home row col)) :
    ∃ u : Thread ℓ, ∃ j,
      u.1.val = w.home.val ∧ u.2.val = 384 ∧ ((tape u).st j).pc = 730 ∧
      j < (runs u).length ∧ ((tape u).st (j+1)).fault = false ∧
      ∀ {a x}, G.ev a = .own u (u,j) 3 (.acc x) → ∃ s, Relation.ReflGen G.CarriedBy a s ∧ G.BasePath s i := by
  obtain ⟨t,_,_,-,-,b,-,cell⟩ := H.cell iss hl
  have entry : ∃ pc p q, Site w f t ⟨0,0,pc⟩ (.bar 2 416 true 0 t.2.val) ∧
      At f G t p 0 i ∧ G.tcgen05 i = true ∧ Mark w f t q .after ∧ 0 < q.outer ∧ q < p := by
    rcases cell with ⟨j,h⟩|⟨-,j,h⟩|⟨j,op,-,h⟩
    · obtain ⟨_,hi⟩ := h.issue
      exact ⟨_,_,_,.engineIn (Fin.ext h.engine.cta) h.engine.warp,h.point,
        Exec.tcgen05_of_asyncOp hi.2,.start b h.engine.warp,Nat.succ_pos _,b.start_mul _ j⟩
    · exact ⟨_,_,_,.engineIn (Fin.ext h.engine.cta) h.engine.warp,h.point,
        Exec.tcgen05_of_asyncOp h.issue.2,.start b h.engine.warp,Nat.succ_pos _,b.start_mul _ j⟩
    obtain ⟨pc,q,site,mark,pos,lt⟩ := h.entry
    exact ⟨pc,_,q,site,h.point,h.tcgen05,mark,pos,lt⟩
  obtain ⟨pc,p,q,site,hi,tc,mark,pos,lt⟩ := entry
  obtain ⟨u,home,lead⟩ := H.lane 384 (by decide)
  have start := Site.engineIn (w := w) (f := f) home (by rw [lead])
  have hlt : (⟨0,0,pc⟩ : Point) < q := Or.inl pos
  have link := H.bar start site hi.reached (Point.trans hlt lt) le_rfl
  obtain ⟨n,hn,pn⟩ := prior_reached (H.matrix.grant home lead) link.sent (by decide)
  have pc₀ : ((tape u).st n).pc = 730 := (H.matrix.pc home hn).symm.trans (congrArg Point.pc pn)
  refine ⟨u,n,congrArg Fin.val home,lead,pc₀,hn,H.next_live hn,?_⟩
  intro a x ha
  have here : At f G u ⟨0,0,730⟩ 3 a := ⟨n,_,hn,pn,ha⟩
  obtain ⟨v,y,j,k,hv,hy,hb,hv',hy'⟩ := link
  obtain ⟨z,_,hz,hf⟩ := H.fence site.home (.inl ⟨rfl,rfl⟩) mark
    (prior_reached (H.before site.home mark) hi.reached lt)
  exact Exec.BasePath.po_acc (hb.trans (Exec.path_after hf (hy.po H.events.upTo hz hlt) (hz.po H.events.upTo hi lt) tc))
    (here.po H.events.upTo hv (by decide)) ha hv'

end Lachesis.FA4Clc.Proof.Matrix
