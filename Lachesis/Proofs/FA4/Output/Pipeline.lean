import Proofs.FA4.Output.Timeline
import Proofs.Kit.Matrix.Handoff

/-! # From the instruction timeline to last writers -/

namespace Lachesis.FA4.Timeline.Facts

open Front Lachesis.FA4.Matrix Out Protocol

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {E B : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t u : Thread ℓ} {i w q x r : E} {p p' a : Point} {l : Loc}
  {c j k row col g : Nat} {o : Bool} {op op' : LaneOp} {b b' : B}
  {D : Timeline ℓ B E} (F : D.Facts c d f G)

include F

theorem not_reads (tw : D.touch t p i w) (hw : G.Writes w) : ¬G.Reads w :=
  fun hr => F.read tw hr (F.toHandoffs.writes_none tw hw)

private theorem same (tw : D.touch t p i w) (tx : D.touch t p' q x)
    (atW : At f G t a 0 i) (atX : At f G t a 0 q)
    (record : ∀ {n r}, (runs t)[n]? = some r → f.pos t n = a → Single r l)
    (hl : G.In w l) (hl' : G.In x l) : i = q ∧ (G.Writes w → G.Writes x → w = x) := by
  obtain ⟨n,y,hn,hp,he⟩ := id atW
  have hg := List.getElem?_eq_getElem hn
  obtain ⟨⟨_,one⟩,single⟩ := record hg hp
  obtain rfl := atW.same_event atX F.events.upTo hg hp one
  exact ⟨rfl,fun hw hx => F.events.unit_write_unique hg he single (F.edge tw).2 (F.edge tx).2
    ⟨hw,F.not_reads tw hw⟩ ⟨hx,F.not_reads tx hx⟩ hl hl'⟩

private theorem writer (m : D.move t i w b j op row col)
    (tw : D.touch t p i w) : op.write = true ↔ G.Writes w := by
  have ho := (F.transfer m).2.2.2.2.1
  constructor
  · intro hw
    simp [hw] at ho
    have hn : ¬G.Reads w := fun hr => F.read tw hr ho
    obtain ⟨⟨_,z⟩,he⟩ := Exec.unitOf_some (F.edge tw).2
    have hz := (Exec.obj_unit he).symm.trans (F.edge tw).1
    cases z <;> simp [Exec.Writes,Exec.Reads,Exec.acc?,he,Op.writes,Op.reads,Op.obj] at hz hn ⊢
  intro hw
  rw [F.toHandoffs.writes_none tw hw] at ho
  split at ho
  · assumption
  contradiction

theorem ordered (row col : Nat) (o : Bool) (g : Nat) :
    (D.occupants G c row col o g).Ordered G := by
  constructor
  · rintro z j x ⟨_,_,_,_,-,-,-,a,-⟩
    exact (F.product a).2.1
  · rintro z j y k w x ⟨b,t,p,i,rfl,rfl,tw,a,-⟩ ⟨b',u,p',q,rfl,hg,tx,a',-⟩ hw h
    obtain ⟨eng,-,pa,hi,arg⟩ := F.product a
    obtain ⟨eng',-,pa',hq,arg'⟩ := F.product a'
    obtain rfl := eng.eq eng'
    have lt : D.mul b o j < D.mul b' o k :=
      F.mul_lt (h.imp_right fun h => ⟨F.inject hg.symm h.1,h.2⟩)
    refine Exec.Pipe.toBase ⟨i,q,_,_,hi,hq,pa.po F.events.upTo pa' lt,?_,nofun⟩
    rcases hw with hw | hw
    · rcases arg' with ho | ho <;> simp [Exec.pipes,F.toHandoffs.writes_none tw hw,ho,hg]
    · rcases arg with ho | ho <;> simp [Exec.pipes,F.toHandoffs.writes_none tx hw,ho,hg]
  · rintro z j w x ⟨b,t,p,i,rfl,rfl,tw,a,l⟩ ⟨b',u,p',q,hp,hg,tx,a',l'⟩
    obtain rfl := F.inject hg hp
    obtain rfl := (F.product a).1.eq (F.product a').1
    exact (F.same tw tx (F.product a).2.2.1 (F.product a').2.2.1 (F.oneProduct a) l l').2
  · rintro z j w x ⟨b,t,p,i,rfl,rfl,tw,a,l⟩ ⟨b',u,p',q,hp,hg,tx,a',l'⟩ hr hx
    obtain rfl := F.inject hg hp
    obtain rfl := (F.product a).1.eq (F.product a').1
    obtain rfl := (F.same tw tx (F.product a).2.2.1 (F.product a').2.2.1 (F.oneProduct a) l l').1
    exact .inl ⟨⟨i,(F.edge tw).2,(F.edge tx).2⟩,fun hw => F.read tw hr (F.toHandoffs.writes_none tw hw),hx⟩
  · rintro z j y w x ⟨b,t,p,i,rfl,rfl,tw,a,-⟩ ⟨b',u,p',q,k,op,rfl,hg,ho,tx,m,-⟩ hp
    exact F.publish a m (F.edge tw).1 (F.edge tx).1 ho hg.symm hp
  · rintro z y k w x ⟨b,t,p,i,j,op,rfl,rfl,ho,tw,m,-⟩ ⟨b',u,p',q,rfl,hg,tx,a,-⟩ hp
    exact F.release m a (F.edge tw).1 (F.edge tx).1 ho hg.symm hp
  · rintro z y w x ⟨b,t,p,i,j,op,rfl,rfl,ho,tw,m,-⟩ ⟨b',u,p',q,k,op',rfl,hg,ho',tx,m',-⟩ hw hp hs
    obtain ⟨ct,ow,pt,it,ot,-⟩ := F.transfer m
    obtain ⟨cu,ou,pu,iu,ou',-⟩ := F.transfer m'
    have he : t = u := Prod.ext (Fin.ext (ct.trans cu.symm))
      (Fin.ext (by rw [ow,ou,ho,ho',hg]))
    subst u
    have hw' := (F.writer m' tx).mpr hw
    have lt := F.lane_lt m m' (ho.trans ho'.symm) hg.symm hw' hp (fun h => hs ((F.writer m tw).mp h))
    refine Exec.Pipe.toBase ⟨_,_,_,_,it,iu,pt.po F.events.upTo pu lt,?_,by cases op <;> nofun⟩
    rw [ot,ou',LaneOp.issue,LaneOp.issue,hw']
    cases op.write <;> rfl
  · rintro z w x ⟨b,t,p,i,j,op,rfl,rfl,ho,tw,m,l⟩ ⟨b',u,p',q,k,op',hp,hg,ho',tx,m',l'⟩ hw hx
    obtain rfl := F.inject hg hp
    have he : op = op' := by
      have h := ho.trans ho'.symm
      have h₁ := (F.writer m tw).mpr hw
      have h₂ := (F.writer m' tx).mpr hx
      cases op <;> cases op' <;> simp [LaneOp.output,LaneOp.write] at h h₁ h₂ ⊢
    subst op'
    obtain ⟨ct,ow,pt,-,-,h₁⟩ := F.transfer m
    obtain ⟨cu,ou,pu,-,-,h₂⟩ := F.transfer m'
    have e : j = k := by cases op <;> simp [Lane.col,Lane.n] at h₁ h₂ <;> omega
    subst k
    obtain rfl : t = u := Prod.ext (Fin.ext (ct.trans cu.symm)) (Fin.ext (ow.trans ou.symm))
    exact (F.same tw tx pt pu (F.oneLane m) l l').2 hw hx
  · rintro z w r ⟨b,t,p,i,j,op,rfl,rfl,ho,tw,m,-⟩ hw ⟨b',u,p',q,k,hp,hg,rfl,tr,a⟩
    have he : op = .pack := by
      have h := (F.writer m tw).mpr hw
      cases op <;> simp [LaneOp.output,LaneOp.write] at h ho ⊢
    subst op
    exact F.supply m a (F.edge tw).1 (F.edge tr).1 hg.symm hp.ge
  · rintro z y k r x ⟨b,t,p,i,j,rfl,rfl,rfl,tr,a⟩ ⟨b',u,p',q,rfl,hg,tx,a',-⟩ hx hp
    obtain ⟨en,hj,pt,it,ot,-⟩ := F.pack a
    obtain ⟨en',-,pu,iu,-⟩ := F.product a'
    obtain rfl := en.eq en'
    have po := pt.po F.events.upTo pu (F.pv_qk hj hg.symm hp)
    exact Exec.Pipe.toBase ⟨_,_,_,_,it,iu,po,by rw [ot,F.toHandoffs.writes_none tx hx]; rfl,nofun⟩
  · rintro z y r x ⟨b,t,p,i,j,rfl,rfl,rfl,tr,a⟩ ⟨b',u,p',q,k,op,rfl,hg,ho,tx,m,-⟩ hp
    exact F.reuse a m (F.edge tr).1 (F.edge tx).1 ho hg.symm hp

theorem matrix_rf (tw : D.touch t p i w) (tr : D.touch u p' q r)
    (hw : G.Writes w) (hr : G.Reads r)
    (hl : G.In w (.cell c row col)) (hl' : G.In r (.cell c row col))
    (ho : output col = o) (hg : g = half col)
    (last : (D.occupants G c row col o g).Last G w r) :
    G.rf w (.cell c row col) r := by
  have hne : w ≠ r := by rintro rfl; exact F.not_reads tw hw hr
  obtain ⟨_,ew⟩ := Exec.unitOf_some (F.edge tw).2
  obtain ⟨_,er⟩ := Exec.unitOf_some (F.edge tr).2
  have hs : G.space (.cell c row col) = .tmem := by rw [F.events.space]; rfl
  refine F.admitted.rf_before_result hr hl'
    (by simp [Exec.IsNc,er]) hw hl (by simp [Exec.IsInit,ew]) hne
    (last.1.on_cell hl hl' hs hne (F.toHandoffs.not_map tw hl) (F.toHandoffs.not_map tr hl')) ?_
  intro x hx lx hn ne
  rcases F.bounds tw tr hl hl' hn lx with h|h|⟨_,_,_,tx⟩
  · exact .inl h
  · exact .inr (.inl h)
  have atCell : (D.occupants G c row col o g).Classified x := by
    obtain ⟨_,_,_,b,t',g',a⟩ := F.classify tx lx
    rw [ho] at a
    refine ⟨D.phase b,?_⟩
    rcases a with ⟨j,ac⟩ | ⟨-,_,af⟩ | ⟨j,op,hop,am⟩
    · exact .inl ⟨j,b,_,_,_,rfl,g'.trans hg.symm,t',ac,lx⟩
    · exact nomatch (F.toHandoffs.writes_none t' hx).symm.trans (F.pack af).2.2.2.2.1
    exact .inr ⟨b,_,_,_,j,op,rfl,g'.trans hg.symm,hop,t',am,lx⟩
  rcases last.2 x atCell hx ne with h | h | h
  · exact .inl (h.on_cell lx hl hs ne (F.toHandoffs.not_map tx lx) (F.toHandoffs.not_map tw hl))
  · exact .inr (.inl (h.on_cell hl' lx hs (by rintro rfl; exact F.not_reads tx hx hr)
      (F.toHandoffs.not_map tr hl') (F.toHandoffs.not_map tx lx)))
  · exact .inr (.inr h)

theorem product_rf (a : D.acc t i w b o j)
    (next : D.acc u q r b o (j+1) ∨
      j = 7 ∧ ∃ k op, op.output = o ∧ D.move u q r b k op row col)
    (tw : D.touch t p i w) (tr : D.touch u p' q r)
    (hw : G.Writes w) (hr : G.Reads r)
    (hl : G.In w (.cell c row col)) (hl' : G.In r (.cell c row col))
    (hcol : baseCol o (D.group b) ≤ col ∧ col < baseCol o (D.group b)+128) :
    G.rf w (.cell c row col) r := by
  obtain ⟨-,ho,hg⟩ := (dest_interval (F.groups b)).mp hcol
  apply F.matrix_rf tw tr hw hr hl hl' ho hg
  apply (F.ordered ..).reduction (z := D.phase b) (j := j) ⟨b,t,p,i,rfl,rfl,tw,a,hl⟩ hw hr _
    (fun h => F.not_reads tr h hr)
  rcases next with d | ⟨hj,k,op,h,d⟩
  · exact .inl ⟨b,u,p',q,rfl,rfl,tr,d,hl'⟩
  exact .inr ⟨hj,b,u,p',q,k,op,rfl,rfl,h,tr,d,hl'⟩

theorem pack_rf (a : D.move t i w b j .pack row col) (feed : D.feed u q r b k col)
    (tw : D.touch t p i w) (tr : D.touch u p' q r)
    (hw : G.Writes w) (hr : G.Reads r)
    (hl : G.In w (.cell c row col)) (hl' : G.In r (.cell c row col)) :
    G.rf w (.cell c row col) r := by
  obtain ⟨-,ho,hg⟩ := (dest_interval (isO := false) (F.groups b)).mp (by
    have := (F.pack feed).2.1
    have := (F.pack feed).2.2.2.2.2
    simp only [baseCol,Bool.false_eq_true,↓reduceIte]
    omega : baseCol false (D.group b) ≤ col ∧ col < baseCol false (D.group b)+128)
  apply F.matrix_rf tw tr hw hr hl hl' ho hg
  exact (F.ordered ..).packed (z := D.phase b) ⟨b,t,p,i,j,.pack,rfl,rfl,rfl,tw,a,hl⟩ hw
    ⟨b,u,p',q,k,rfl,rfl,rfl,tr,feed⟩

theorem carry_rf (hn : D.phase b' = D.phase b + 1) (hg : D.group b' = D.group b)
    (src : (D.acc t i w b true 7 ∧
      ∀ ⦃t' i' x' j⦄, D.move t' i' x' b j .rescaleSt row col → False) ∨
      ∃ j, D.move t i w b j .rescaleSt row col)
    (a : D.acc u q r b' true 0)
    (tw : D.touch t p i w) (tr : D.touch u p' q r)
    (hw : G.Writes w) (hr : G.Reads r)
    (hl : G.In w (.cell c row col)) (hl' : G.In r (.cell c row col))
    (hcol : baseCol true (D.group b) ≤ col ∧ col < baseCol true (D.group b)+128) :
    G.rf w (.cell c row col) r := by
  obtain ⟨-,ho,grp⟩ := (dest_interval (isO := true) (F.groups b)).mp hcol
  apply F.matrix_rf tw tr hw hr hl hl' ho grp
  apply (F.ordered ..).carry (z := D.phase b) _ hw ⟨b',u,p',q,hn,hg,tr,a,hl'⟩ hr
  rcases src with ⟨ac,skip⟩ | ⟨j,am⟩
  · refine .inl ⟨⟨b,t,p,i,rfl,rfl,tw,ac,hl⟩,?_⟩
    rintro x ⟨b',v,p₀,y,j,op,hp,hg',hop,tx,m,-⟩ hx
    obtain rfl := F.inject hg' hp
    have h := (F.transfer m).2.2.2.2.1
    rw [F.toHandoffs.writes_none tx hx] at h
    have he : op = .rescaleSt := by
      cases op <;> simp [LaneOp.output,LaneOp.write] at h hop ⊢
    subst op
    exact skip m
  exact .inr ⟨b,t,p,i,j,.rescaleSt,rfl,rfl,rfl,tw,am,hl⟩

#print axioms ordered
#print axioms matrix_rf
end Lachesis.FA4.Timeline.Facts
