import Proofs.FA4.Protocol.Entry
import Proofs.Kit.Matrix.Handoff
import Proofs.FA4.Matrix.Trace

/-!
# Before the first use

An ordinary access is after barrier 0. A bulk-copy credit and a commit
arrival are reached by D-INIT through the issuing instruction. In the
commit case use a real after-fence between the barrier and the issue.
-/

namespace Lachesis.FA4.Protocol

open Lachesis.Front Lachesis.Exec.Protocol

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)} {E : Type}
  {f : Profile ℓ runs} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t : Thread ℓ} {p : Point} {k b m : Nat} {a q z e : E} {c : Fin ℓ.nctas}

theorem Context.commit_path (h : Context d f G) (hm : Matrix.Trace d f)
    (hq : At f G t entryPt 3 q)
    (he : At f G t p 0 e) (ha : G.issueOf a = some e) (hl : Label f t p (.commit b m)) :
    G.BasePath q e := by
  obtain ⟨hw,ho,hi,hpc⟩ := placement hl
  let p' : Point := ⟨p.outer,0,665⟩
  have hprior : f.Prior d t p' := hm.mandatory (by
    exact ⟨ho,hi,rfl,hw,rfl⟩)
  have hp : p' < p := by
    exact .inr ⟨rfl,(Nat.eq_zero_or_pos p.inner).symm.imp_right
      (fun h' => ⟨h'.symm,hpc⟩)⟩
  obtain ⟨i,x,hi',rfl,hev⟩ := he
  obtain ⟨j,hj,hp'⟩ := hprior.prior hi' hp
  have hr := List.getElem?_eq_getElem (lt_trans hj hi')
  have hmark := hm.mark (m := .after) hr (by rw [hp']; rfl)
  change (runs t)[j] = ⟨[[.fence .tcAfter]],[]⟩ at hmark
  have hm' : ownAt runs t j 0 0 = some (.fence .tcAfter) := by
    rw [ownAt,hr,hmark]; rfl
  have he' : At f G t (f.pos t i) 0 e := ⟨i,x,hi',rfl,hev⟩
  obtain ⟨_,_,hr',hi'',hrec⟩ := h.trace.record he'.reached hl
  obtain ⟨_,rfl⟩ := hrec
  have hiss := he'.single h.cut.events hr' hi'' (by rfl)
  have hn : ¬G.Writes e := by simp [Exec.Writes,Exec.acc?,hiss]
  obtain ⟨y,hy⟩ := h.cut.prior hev (.inr ⟨⟨a,ha⟩,hn⟩) (.inl hj) hm'
  have hya : At f G t p' 0 y := ⟨j,_,lt_trans hj hi',hp',hy⟩
  exact Exec.path_after hy (hq.po h.cut.events hya (.inl ho))
    (h.cut.events.order hy hev (.inl hj)) (by simp [Exec.tcgen05,hiss,AsyncOp.tcgen05,AsyncOp.committed])

theorem Touch.origin (ha : Touch f G c (.mb b) a) (h : Context d f G) :
    ∃ t : Thread ℓ, ∃ p k e, t.1 = c ∧ entryPt < p ∧ At f G t p k e ∧
      (a = e ∨ G.issueOf a = some e ∧ G.obj a ∧
        (G.tcgen05 e = false ∨ k = 0 ∧ ∃ m, Label f t p (.commit b m))) := by
  cases ha with
  | test hc hl hw ha =>
    exact ⟨_,_,0,a,hc,hl.mb_later hw (by simp),ha,.inl rfl⟩
  | wait hc hl hs ha =>
    have hp := hl.mb_later (Site.wait_word hs) (by rintro _ rfl; cases hs)
    exact ⟨_,_,_,a,hc,hp,ha,.inl rfl⟩
  | @update t p s m j hc hl hs ha =>
    have hp := hl.mb_later (Site.send_shape hl.shape hs).1 (by rintro _ rfl; cases hs)
    cases s <;> first | exact ⟨_,_,_,a,hc,hp,ha,.inl rfl⟩ | simp [Site.sends] at hs
    case load =>
      obtain ⟨e,he,hi,hsg,_⟩ := ha
      obtain ⟨_,_,hr,hp',hrec⟩ := h.trace.record he.reached hl
      obtain ⟨_,_,_,_,rfl,_⟩ := hrec
      have hiss := he.single h.cut.events hr hp' (by rfl)
      exact ⟨_,_,0,e,hc,hp,he,.inr ⟨hi,hsg,.inl (by simp [Exec.tcgen05,hiss,AsyncOp.tcgen05,AsyncOp.committed])⟩⟩
    case commit =>
      obtain ⟨e,he,hi,hsg,_⟩ := ha
      obtain ⟨rfl,_,_⟩ := hs
      exact ⟨_,_,0,e,hc,hp,he,.inr ⟨hi,hsg,.inr ⟨rfl,_,hl⟩⟩⟩

theorem Context.initialize (h : Context d f G) (hm : Matrix.Trace d f)
    (ha : Touch f G c (.mb b) a) : ∃ z, Fresh f G c b z ∧ G.Cause z a := by
  obtain ⟨t,p,k,e,rfl,hp,he,hu⟩ := ha.origin h
  have ht : t.2.val < 512 := by rw [← h.block]; exact t.2.isLt
  have hl := Label.entry f t ht
  obtain ⟨q,hq,_⟩ := he.wait_before h.trace h.cut.events hl rfl hp
  obtain ⟨z,hz,hpath⟩ := h.entry_init hq ha.valid
  obtain ⟨_,_,_,_,hev⟩ := hz.event h
  have hq0 := (hq.ordinary hl rfl h).1
  have ordinary : G.tcgen05 e = false → G.BasePath z e :=
    fun htc => hpath.trans (Exec.CausalPo.ordinary (At.po hq h.cut.events he hp) hq0 htc).base
  refine ⟨z,hz,?_⟩
  rcases hu with rfl | ⟨hi,hsg,htc⟩
  · have he0 : G.tcgen05 a = false := by
      obtain ⟨_,x,_,_,hx⟩ := he
      have ho := (ha.info (keep := fun _ => True) h).2.1
      cases x <;> simp [Exec.obj,Exec.acc?,hx,Exec.tcgen05] at ho ⊢
    exact h.admitted.base_cause (ordinary he0) (Exec.proxy_own hev)
      (ha.onWord h).proxy
  · refine .inr (.inr ⟨⟨_,_,_,_,_,hev⟩,hsg,?_,⟨e,hi,?_⟩⟩)
    · intro l; simp [Exec.In,hz.fp h,(ha.onWord h).fp]
    · rcases htc with htc | ⟨rfl,m,hl⟩
      · exact (ordinary htc).reach
      exact Exec.BasePath.reach (hpath.trans (h.commit_path hm hq he hi hl))

theorem Context.mb_word (h : Context d f G) (hm : Matrix.Trace d f)
    (ha : Touch f G c (.mb b) a) : ∃ z, (plan f G (fun _ => True)).Word G (c,.mb b) z ∧ Fresh f G c b z := by
  obtain ⟨z,hz,_⟩ := h.initialize hm ha
  refine ⟨z,hz.word h trivial (fun _ hx => hx.unique hz h) ?_,hz⟩
  intro x hx
  obtain ⟨z',hz',hc⟩ := h.initialize hm hx
  exact hz'.unique hz h ▸ hc

end Lachesis.FA4.Protocol
