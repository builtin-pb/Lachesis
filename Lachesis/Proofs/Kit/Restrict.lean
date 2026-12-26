import Proofs.Kit.Round
import Tools.ExtendRel

/-!
# Restricting an admitted execution

Keep events with their issuers and copy sources (`RestrictsTo`) and the source of every byte they read.
Restrict reads-from, coherence and the Fence-SC order. This suffices for admission of the smaller execution.
Each group wait there has witnesses in the original execution too (`CommitsBetween`).

None of the fault, race, stall or completion judgments is assumed hereditary.
-/

namespace Lachesis.Exec

set_option linter.unusedSectionVars false

variable {I : Ids} {E : Type}

/-- A restriction closed under reads-from, retaining the observed relations. -/
structure Closed (G : Exec I E) (D : E → Prop) (H : Exec I {e // D e}) : Prop where
  res : G.RestrictsTo D H
  source : ∀ a l b, D b → G.rf a l b → D a
  rf : ∀ a l b, H.rf a l b ↔ G.rf a.val l b.val
  co : ∀ a b, H.co a b ↔ G.co a.val b.val
  sc : ∀ a b, H.sc a b ↔ G.sc a.val b.val

namespace Closed

variable {G : Exec I E} {D : E → Prop} {H : Exec I {e // D e}} (h : G.Closed D H)

include h

private theorem reads (x : {e // D e}) : H.Reads x ↔ G.Reads x.val := (h.res.agree x).2.1
private theorem fp (x : {e // D e}) : H.fp x = G.fp x.val := (h.res.agree x).1
private theorem mem (x : {e // D e}) : H.IsMemOp x ↔ G.IsMemOp x.val :=
  or_congr (h.reads x) (h.res.Writes x)
private theorem overlap (x y : {e // D e}) : H.Overlap x y ↔ G.Overlap x.val y.val := by
  simp only [Overlap, h.res.In]
private theorem same (x y : {e // D e}) : H.SameFp x y ↔ G.SameFp x.val y.val := by
  simp only [SameFp, h.res.In]

private theorem acc (x : {e // D e}) :
    G.acc? x.val = (H.acc? x).map fun a => ⟨a.1, a.2.mapR Subtype.val⟩ := by
  unfold Exec.acc?
  rw [← h.res.1]
  cases H.ev x with
  | init | unit => rfl
  | own t r k y =>
    cases y with
    | acc a =>
      simp only [Event.mapE,Option.map_some,Op.mapR_mapR]
      congr; funext u; exact u.elim
    | _ => rfl

private theorem issue (x : {e // D e}) : G.issueOf x.val = (H.issueOf x).map Subtype.val := by
  unfold Exec.issueOf
  rw [← h.res.1]
  cases H.ev x <;> rfl

private theorem async (x : {e // D e}) : G.asyncOp x.val = H.asyncOp x := by
  unfold Exec.asyncOp
  rw [← h.res.1]
  cases H.ev x <;> first | rfl | (cases ‹Ev I.Loc› <;> rfl)

private theorem thread (x : {e // D e}) : H.thOf x = G.thOf x.val := by
  unfold Exec.thOf
  rw [← h.res.1]
  cases H.ev x with
  | init | own => rfl
  | unit i a => simp only [Event.mapE,← h.res.1]; cases H.ev i <;> rfl

private theorem cta (x : {e // D e}) : H.ctaOf x = G.ctaOf x.val := by
  unfold Exec.ctaOf
  rw [← h.res.1,h.thread,h.res.2.2.1,h.res.2.2.2.2.1,h.res.2.2.2.2.2.1]
  cases H.ev x <;> cases G.thOf x.val <;> rfl

private theorem clu (x : {e // D e}) : H.cluOf x = G.cluOf x.val := by
  simp only [cluOf,h.cta,h.res.2.2.2.1]

private theorem proxy (x : {e // D e}) : H.proxy x = G.proxy x.val := by
  unfold Exec.proxy
  rw [← h.res.1]
  cases H.ev x with
  | own t r k y => cases y with
    | acc a => rcases a with ⟨_,a⟩; cases a <;> rfl
    | _ => rfl
  | _ => simp [Event.mapE,h.async,h.res.2.2.2.2.1]

private theorem obj (x : {e // D e}) : H.obj x = G.obj x.val := by
  simp only [Exec.obj,h.acc]
  cases H.acc? x <;> simp

private theorem upd (x : {e // D e}) : H.upd? x = G.upd? x.val := by
  unfold Exec.upd?
  rw [h.acc]
  rcases H.acc? x with _ | ⟨_, o⟩
  · rfl
  · cases o <;> rfl

private theorem blocks (x : {e // D e}) : H.blocks x = G.blocks x.val := by
  simp only [Exec.blocks,h.acc]
  cases H.acc? x <;> simp

private theorem operand (x : {e // D e}) : H.operand? x = G.operand? x.val := by
  simp only [Exec.operand?,h.acc]
  cases H.acc? x <;> simp

private theorem scope? (x : {e // D e}) : H.scope? x = G.scope? x.val := by
  unfold Exec.scope?
  rw [← h.res.1,h.acc]
  cases H.ev x <;> cases H.acc? x <;> simp [Event.mapE]
  all_goals cases ‹Ev I.Loc› <;> first | rfl | (cases ‹Fence› <;> rfl)

private theorem strong (x : {e // D e}) : H.strong x = G.strong x.val := by simp only [Exec.strong,h.scope?]

private theorem rel (x : {e // D e}) : H.rel x = G.rel x.val := by
  unfold Exec.rel
  rw [← h.res.1,h.acc]
  cases H.ev x <;> cases H.acc? x <;> simp [Event.mapE]
  all_goals cases ‹Ev I.Loc› <;> first | rfl | (cases ‹Fence› <;> rfl)

private theorem acq (x : {e // D e}) : H.acq x = G.acq x.val := by
  unfold Exec.acq
  rw [← h.res.1,h.acc]
  cases H.ev x <;> cases H.acc? x <;> simp [Event.mapE]
  all_goals cases ‹Ev I.Loc› <;> first | rfl | (cases ‹Fence› <;> rfl)

private theorem scope (x y : {e // D e}) : H.ScopeIncludes x y ↔ G.ScopeIncludes x.val y.val := by
  unfold ScopeIncludes
  rw [h.scope?]
  split <;> simp [h.cta,h.clu,deviceOf,launchAt]

private theorem address (x : {e // D e}) : H.address x = G.address x.val := by
  unfold Exec.address
  rw [← h.res.1]
  cases H.ev x <;> rfl

private theorem ms (x y : {e // D e}) : H.MorallyStrong x y ↔ G.MorallyStrong x.val y.val := by
  simp only [MorallyStrong,SameThread,h.thread,h.res.own_iff,h.scope,h.proxy,h.mem,h.same,h.address,h.scope?]

private theorem isStart (x : {e // D e}) : H.IsStart x ↔ G.IsStart x.val := by simp only [IsStart,h.res.own_iff]

private theorem waitsFor (x : {e // D e}) (t : I.Th) : H.WaitsFor x t ↔ G.WaitsFor x.val t := by
  simp only [WaitsFor,h.thread,h.isStart,h.res.own_iff,Prereq,InFlight,launchOf,h.res.2.2.1,h.res.2.2.2.1]

private theorem afterGrid (x y : {e // D e}) : H.AfterGrid x y ↔ G.AfterGrid x.val y.val := by
  simp only [AfterGrid,h.thread,h.waitsFor]

private theorem inFlight (t t' : I.Th) : H.InFlight t t' ↔ G.InFlight t t' := by
  simp only [InFlight,launchOf,h.res.2.2.1,h.res.2.2.2.1]

private theorem starts {x y : {e // D e}} (hs : H.Starts x y) : G.Starts x.val y.val := by
  simp only [Starts,LetsStart,Triggers,h.afterGrid,h.isStart,h.rel,h.res.Writes,h.scope,h.thread,h.inFlight,h.res.po,h.res.own_iff] at hs ⊢
  exact hs.imp_right fun ⟨a,b,c,d,z,r⟩ => ⟨a,b,c,d,z.val,r⟩

private theorem atomic (x y : {e // D e}) : H.AtomicWith x y ↔ G.AtomicWith x.val y.val := by
  simp only [AtomicWith,h.ms,h.obj,h.same]

private theorem waitSat (ha : G.WaitsSatisfied) : H.WaitsSatisfied := by
  intro r a he hb
  have hp : (⟨a.1,a.2.mapR Subtype.val⟩ : Σ p, Op E p) ∈ G.acc? r.val := by
    rw [h.acc,Option.mem_def.mp he]; rfl
  simpa using ha _ _ hp (by simpa using hb)

private theorem wf (ha : G.WF) : H.WF := by
  constructor
  · intro w l r hr
    simp only [h.res.Writes,h.reads,h.res.In]
    exact ha.rf_wf _ _ _ ((h.rf _ _ _).mp hr)
  · intro r l hd hm
    obtain ⟨w,hw⟩ := ha.rf_total _ _ ((h.reads _).mp hd) ((h.res.In _ _).mp hm)
    exact ⟨⟨w,h.source _ _ _ r.property hw⟩,(h.rf _ _ _).mpr hw⟩
  · intro w w' l r hr hr'
    exact Subtype.ext (ha.rf_unique _ _ _ _ ((h.rf _ _ _).mp hr) ((h.rf _ _ _).mp hr'))
  · intro r hd
    have hr := ha.rv_wf _ ((h.reads _).mp hd)
    rw [h.fp,h.res.rv]
    unfold Returns at hr ⊢
    rw [h.res.2.2.2.2.1]
    rcases hr with ⟨ho,u,p,hf,hv⟩ | ⟨hk,parts⟩
    · let x : {e // D e} := ⟨u,h.source _ _ _ r.property hf⟩
      exact .inl ⟨ho,x,p,(h.rf _ _ _).mpr hf,by rwa [h.res.wv]⟩
    refine .inr ⟨hk, fun w l hw => ?_⟩
    rw [h.res.wv,h.fp]
    exact parts w.val l ((h.rf _ _ _).mp hw)
  · intro x y hc
    simp only [h.res.Writes,h.overlap]
    exact ha.co_wf _ _ ((h.co _ _).mp hc)
  · exact fun a => mt (h.co _ _).mp (ha.co_irrefl _)
  · exact fun a b c hab hbc ov => (h.co _ _).mpr
      (ha.co_trans _ _ _ ((h.co _ _).mp hab) ((h.co _ _).mp hbc) ((h.overlap _ _).mp ov))
  · intro a b hw hw' ho ne
    rw [h.co,h.co]
    exact ha.co_total _ _ ((h.res.Writes _).mp hw) ((h.res.Writes _).mp hw') ((h.overlap _ _).mp ho)
      (mt Subtype.ext ne)
  · intro a b hi hw' ho ne
    exact (h.co _ _).mpr (ha.co_init _ _ ((h.res.IsInit _).mp hi)
      ((h.res.Writes _).mp hw') ((h.overlap _ _).mp ho) (mt Subtype.ext ne))
  · intro a b hs
    simp only [ScFence,h.res.own_iff]
    exact ha.sc_wf _ _ ((h.sc _ _).mp hs)
  · intro a b ha' hb hm ne
    simp only [ScFence,h.res.own_iff] at ha' hb
    rw [h.sc,h.sc]
    exact ha.sc_total _ _ ha' hb ((h.ms _ _).mp hm) (mt Subtype.ext ne)

variable {x y : {e // D e}}

private theorem issued {c : AsyncOp} (hc : H.Issued x y c) : G.Issued x.val y.val c := by
  simp only [Issued,h.issue,h.async,hc.1,hc.2,Option.map_some,and_self]

private theorem group (bulk : Bool) (c : {e // D e}) :
    H.IsCommitGroup bulk c ↔ G.IsCommitGroup bulk c.val := by simp only [IsCommitGroup,h.res.own_iff]

private theorem commits {bulk k} (hc : H.CommitsBetween bulk x y k) : G.CommitsBetween bulk x.val y.val k := by
  induction k generalizing x with
  | zero => exact h.res.po.mp hc
  | succ k ih =>
    obtain ⟨a,h₁,hg,hn⟩ := hc
    exact ⟨a.val,h.res.po.mp h₁,(h.group ..).mp hg,ih hn⟩

private theorem completed (hc : H.CompletedBy x y) : G.CompletedBy x.val y.val := by
  refine ⟨(h.obj _) ▸ hc.1,?_⟩
  rcases hc.2 with ⟨⟨i,hx,hy⟩,hs⟩ | ⟨j,c,hi,ha⟩
  · exact .inl ⟨⟨i.val,by rw [h.issue,hx]; rfl,by rw [h.issue,hy]; rfl⟩,(h.obj _) ▸ hs⟩
  refine .inr ⟨j.val,c,h.issued hi,?_⟩
  unfold TrackedByArm at ha ⊢
  rw [← h.res.1]
  generalize H.ev y = ey at ha ⊢
  cases ey with
  | init => contradiction
  | unit i s =>
    simp only [Event.mapE,h.async]
    exact ⟨h.res.po.mp ha.1,ha.2⟩
  | own t r k e =>
    cases e <;> try contradiction
    case asyncWait d =>
      cases d with
      | group _ _ => exact ⟨by rw [← h.proxy]; exact ha.1,h.commits ha.2⟩
      | groupRead _ => exact ⟨by rw [← h.proxy]; exact ha.1,h.commits ha.2.1,by rw [← h.operand]; exact ha.2.2⟩
      | tc _ => exact ⟨h.res.po.mp ha.1,ha.2⟩
      | _ => exact ha.elim

private theorem pipe (hp : H.Pipe x y) : G.Pipe x.val y.val := by
  obtain ⟨i,j,a,b,hi,hj,ho,hp⟩ := hp
  exact ⟨_,_,_,_,h.issued hi,h.issued hj,h.res.po.mp ho,by rw [← h.operand,← h.operand]; exact hp.1,fun e => (h.overlap _ _).mp (hp.2 e)⟩

private theorem from_ (hf : H.ReadsFrom x y) : G.ReadsFrom x.val y.val :=
  ⟨hf.1.imp fun _ => (h.rf _ _ _).mp, fun l hl => (h.rf _ _ _).mp (hf.2 l ((h.res.In _ _).mpr hl))⟩

private theorem obs (ho : H.Obs x y) : G.Obs x.val y.val := by
  rcases ho with ho | ⟨ho,hm⟩
  · left
    exact Relation.TransGen.lift Subtype.val (fun a b ⟨hf,hs⟩ =>
      ⟨h.from_ hf,(h.ms a b).mp hs⟩) x y ho
  · right
    refine ⟨?_,(h.ms _ _).mp hm⟩
    exact Relation.TransGen.lift Subtype.val (fun a b ⟨hf,hs⟩ =>
      ⟨h.from_ hf,(h.atomic a b).mp hs⟩) x y ho

private theorem release (hr : H.RelPattern x y) : G.RelPattern x.val y.val := by
  refine ⟨(h.rel _) ▸ hr.1,?_⟩
  rcases hr.2 with rfl | ⟨hs,⟨hp,hf⟩|⟨hm,i,hi,ha,hp⟩⟩
  · exact .inl rfl
  · simp only [h.res.Writes,h.same,h.address] at hf
    exact .inr ⟨(h.strong _) ▸ hs,.inl ⟨h.res.po.mp hp,hf⟩⟩
  · rw [h.res.Writes] at hm
    exact .inr ⟨(h.strong _) ▸ hs,.inr ⟨hm,i.val,by rw [h.issue,hi]; rfl,by rwa [h.async],h.res.po.mp hp⟩⟩

private theorem heads (ha : H.HeadsAcquire x) : G.HeadsAcquire x.val := by
  obtain ⟨a,hm,hr,hq⟩ := ha
  exact ⟨⟨a.1,a.2.mapR Subtype.val⟩,by rw [h.acc,Option.mem_def.mp hm]; rfl,by simpa using hr,
    fun q => by simpa using hq (by simpa using q)⟩

private theorem acquire (ha : H.AcqPattern x y) : G.AcqPattern x.val y.val := by
  refine ⟨h.heads ha.1,(h.acq _) ▸ ha.2.1,?_⟩
  rcases ha.2.2 with rfl | ⟨hs,hp,hf|⟨hh,he⟩⟩
  · exact .inl rfl
  · rw [h.reads] at hf
    exact .inr ⟨(h.strong _) ▸ hs,h.res.po.mp hp,.inl hf⟩
  · exact .inr ⟨(h.strong _) ▸ hs,h.res.po.mp hp,.inr ⟨h.heads hh,(h.same _ _).mp he.1,by simpa only [h.address] using he.2⟩⟩

private theorem sync (hs : H.Sync x y) : G.Sync x.val y.val := by
  refine ⟨?_,(h.ms ..).mp hs.2.1,mt Subtype.ext hs.2.2⟩
  rcases hs.1 with hsc|⟨w,r,hr,ho,ha⟩
  · exact .inl ((h.sc ..).mp hsc)
  · exact .inr ⟨_,_,h.release hr,h.obs ho,h.acquire ha⟩

private theorem wait (hw : H.IsWait x) : G.IsWait x.val := by
  rcases hw with hb|⟨u,hu⟩
  · exact .inl (by rwa [← h.blocks])
  · exact .inr ⟨_,hu.imp h.completed (h.afterGrid _ _).mp⟩

private theorem effect (he : H.Effect x) : G.Effect x.val := by
  rcases he with hw|ho|⟨u,hu⟩|he
  · exact .inl ((h.res.Writes _).mp hw)
  · exact .inr (.inl (by rwa [← h.obj]))
  · exact .inr (.inr (.inl ⟨u.val,by rw [h.issue,hu]; rfl⟩))
  · simp only [IsExit,h.res.own_iff] at he
    exact .inr (.inr (.inr he))

private theorem enables (he : H.Enables x y) : G.Enables x.val y.val := by
  rcases he with ⟨hw,hp,ha|⟨he,hd⟩⟩|hi|⟨hc,hn⟩|hg
  · exact .inl ⟨h.wait hw,h.res.po.mp hp,.inl (by rwa [← h.acq])⟩
  · simp only [WriteOnly,h.reads,h.res.Writes,h.strong,h.overlap] at hd
    exact .inl ⟨h.wait hw,h.res.po.mp hp,.inr ⟨h.effect he,hd⟩⟩
  · exact .inr (.inl (by rw [h.issue,hi]; rfl))
  · simp only [h.reads,h.res.Writes] at hn
    exact .inr (.inr (.inl ⟨h.completed hc,hn⟩))
  · exact .inr (.inr (.inr ((h.afterGrid _ _).mp hg)))

private theorem kinds (z : {e // D e}) :
    H.tcgen05 z = G.tcgen05 z.val ∧
    H.tcBeforeFence z = G.tcBeforeFence z.val ∧ H.tcAfterFence z = G.tcAfterFence z.val := by
  have hi : (H.issueOf z).bind H.asyncOp = (G.issueOf z.val).bind G.asyncOp := by
    rw [h.issue]; cases H.issueOf z <;> simp [h.async]
  simp only [tcgen05,tcBeforeFence,tcAfterFence,hi,← h.res.1]
  cases H.ev z with
  | own _ _ _ e =>
    cases e <;> try exact ⟨rfl,rfl,rfl⟩
    case fence f => cases f <;> exact ⟨rfl,rfl,rfl⟩
    case asyncWait d => cases d <;> exact ⟨rfl,rfl,rfl⟩
    case acc a =>
      obtain ⟨_, o⟩ := a
      cases o <;> exact ⟨rfl,rfl,rfl⟩
  | _ => exact ⟨rfl,rfl,rfl⟩

private theorem restricts (hr : H.Restricts x y) : G.Restricts x.val y.val := by
  unfold Exec.Restricts at hr ⊢
  rw [← h.res.1 x]
  cases hx : H.ev x with
  | own t r k e =>
    rw [hx] at hr
    cases e with
    | fence fn =>
      cases fn with
      | restricted c =>
        cases c
        · exact ⟨by simpa only [IsMbarInit,h.res.own_iff] using hr.1,h.res.po.mp hr.2⟩
        · exact ⟨(h.mem y).1 hr.1,fun l hl => by
            rw [← h.res.2.2.2.2.1,← h.res.2.2.2.2.2.1,← h.cta]; exact hr.2 l ((h.res.In y l).2 hl)⟩
        · exact ⟨(h.mem y).1 hr.1,fun l hl => by
            rw [← h.res.2.2.2.2.1,← h.res.2.2.2.2.2.1,← h.clu,← h.res.2.2.2.1]
            exact hr.2 l ((h.res.In y l).2 hl)⟩
      | _ => trivial
    | _ => trivial
  | _ => trivial

private theorem allocator : H.allocator x = G.allocator x.val := by
  simp only [Exec.allocator,(h.kinds x).1,Exec.acc?,← h.res.1]
  cases H.ev x with
  | own _ _ _ e => cases e <;> rfl
  | _ => rfl

private theorem carries (hc : H.Carries z x y) : G.Carries z.val x.val y.val := by
  rcases hc with hp|⟨hs,hx,hy⟩|⟨⟨hb,hf,w,r,hw,ho,hbr,hp⟩,l,hl,hs⟩|hp|⟨hi,ho⟩|hg
  · refine .inl ?_
    simpa only [CausalPo,h.res.po,(h.kinds x).1,(h.kinds y).1,(h.kinds x).2.1,(h.kinds y).2.2,h.allocator] using hp
  · exact .inr (.inl ⟨h.sync hs,h.restricts hx,h.restricts hy⟩)
  · exact .inr (.inr (.inl ⟨⟨by rw [← (h.kinds x).2.1]; exact hb,by rw [← (h.kinds y).2.2]; exact hf,w.val,r.val,
      hw.imp (congrArg _) h.res.po.mp,h.obs ho,by rw [← h.blocks]; exact hbr,h.res.po.mp hp⟩,
      l,(h.res.In _ l).1 hl,by rw [← h.res.2.2.2.2.1]; exact hs⟩))
  · exact .inr (.inr (.inr (.inl (h.pipe hp))))
  · exact .inr (.inr (.inr (.inr (.inl ⟨by rw [h.issue,hi]; rfl,(h.obj _) ▸ ho⟩))))
  · exact .inr (.inr (.inr (.inr (.inr (h.starts hg)))))

private theorem along (hc : H.Along z x y) : G.Along z.val x.val y.val :=
  Relation.ReflTransGen.lift Subtype.val (fun _ _ e => h.carries e) _ _ hc

private theorem baseCause (hc : H.BaseCause x y) : G.BaseCause x.val y.val := by
  obtain ⟨s,hs,hy⟩ := hc
  refine ⟨s.val,?_,h.along hy⟩
  rcases hs with _|(hc|⟨hu,c,hcs,w,⟨hf,hm⟩,t,r,k,k',a,b,hx,hw,hk⟩|⟨ha,hp⟩|hg)
  · exact .refl
  · exact .single (.inl (h.completed hc))
  · exact .single (.inr (.inl ⟨h.upd _ ▸ hu,c.val,h.res.po.mp hcs,w.val,⟨h.from_ hf,(h.ms _ _).mp hm⟩,
      t,r,k,k',a,b,h.res.own_iff.mp hx,h.res.own_iff.mp hw,hk⟩))
  · exact .single (.inr (.inr (.inl ⟨h.allocator ▸ ha,h.res.po.mp hp⟩)))
  · exact .single (.inr (.inr (.inr ((h.afterGrid _ _).mp hg))))

private theorem origin (x : {e // D e}) : H.originCta x = G.originCta x.val := by
  unfold Exec.originCta
  rw [← h.res.1]
  cases H.ev x <;> simp [Event.mapE,h.cta]

private theorem proxyFence {q f : {e // D e}} (hp : H.ProxyFence q f x) : G.ProxyFence q.val f.val x.val := by
  obtain ⟨hc,hp⟩ := hp
  refine ⟨by simpa only [h.cta,h.origin] using hc,?_⟩
  split at hp
  · next hq hf =>
    rw [h.res.own_iff.mp hq,h.res.own_iff.mp hf]
    simp only [h.proxy,h.res.In,h.res.2.2.2.2.1,h.res.2.2.2.2.2.1,h.cta] at hp
    exact ⟨congrArg _ hp.1,hp.2⟩
  · next hq hf =>
    rw [h.res.own_iff.mp hq,h.res.own_iff.mp hf]
    exact ⟨by rw [← h.proxy]; exact hp.1,h.restricts hp.2⟩
  · next hq hf =>
    rw [h.res.own_iff.mp hq,h.res.own_iff.mp hf]
    simpa only [h.operand,deviceOf,launchAt,h.clu] using hp
  · next hq hf =>
    rw [h.res.own_iff.mp hq,h.res.own_iff.mp hf]
    exact ⟨congrArg _ hp.1,by rw [← h.proxy]; exact hp.2⟩
  · exact hp.elim

private theorem surfaces (hs : H.Surfaces x y) : G.Surfaces x.val y.val := by
  rcases hs with hg|hf|hs|⟨⟨i,hi,hb⟩,hc,hw⟩
  · exact .inl (by rw [← h.proxy]; exact hg)
  · exact .inr (.inl (h.proxyFence hf))
  · split at hs
    · next ht => exact .inr (.inr (.inl (by rw [if_pos (h.proxy _ ▸ ht)]; exact (h.afterGrid _ _).mp hs)))
    · next ht => exact .inr (.inr (.inl (by rw [if_neg (h.proxy _ ▸ ht)]; exact let ⟨_,_,_,hs⟩ := hs; ⟨_,_,_,h.res.own_iff.mp hs⟩)))
  · exact .inr (.inr (.inr ⟨⟨i.val,by rw [h.issue,hi]; rfl,by rwa [h.async]⟩,h.completed hc,
      hw.imp (by rw [h.proxy]; exact id) fun hw _ _ _ _ he => hw _ _ _ _ (h.res.own_iff.mpr he)⟩))

private theorem proxyPreserved (hp : H.ProxyPreserved x y) : G.ProxyPreserved x.val y.val := by
  obtain ⟨hne,hp⟩ := hp
  have across {f e} (ha : H.Across x y f e) : G.Across x.val y.val f.val e.val :=
    ha.imp (fun ⟨ha,hl⟩ => ⟨by simpa only [h.address] using ha,h.along hl⟩) fun ⟨a,hs,ha,he⟩ =>
      ⟨a.val,hs.imp (by simp only [h.res.own_iff]; exact id) (h.isStart a).mp,h.along ha,h.along he⟩
  refine ⟨mt Subtype.ext hne,hp.imp (by simp only [h.proxy,h.cta,h.address]; exact And.imp_left h.baseCause) ?_⟩
  rintro ⟨f,hf,hs,hy⟩
  refine ⟨f.val,h.baseCause hf,h.surfaces hs,
    hy.imp (by rw [h.proxy]; exact And.imp_right across) ?_⟩
  rintro ⟨q,g,hg,hq,hqg,hy⟩
  exact ⟨q.val,g.val,h.proxyFence hg,across hq,h.along hqg,h.along hy⟩

/-- A causal path inside the restriction is still a causal path in the original execution. -/
theorem cause (hc : H.Cause x y) : G.Cause x.val y.val := by
  rcases hc with hp|⟨z,ho,hp⟩|hv|⟨hi,hs,i,hi',hb⟩
  · exact .inl (h.proxyPreserved hp)
  · exact .inr (.inl ⟨_,h.obs ho,h.proxyPreserved hp⟩)
  · obtain ⟨hp,w,hg,ha,hl⟩ := hv
    exact .inr (.inr (.inl ⟨by rwa [← h.proxy],w.val,(h.afterGrid _ _).mp hg,h.along ha,
      by simpa only [launchAt,h.clu] using hl⟩))
  · simp only [IsMbarInit,h.res.own_iff] at hi
    exact .inr (.inr (.inr ⟨hi,(h.obj _) ▸ hs,
      i.val,by rw [h.issue,hi']; rfl,h.baseCause hb⟩))

private theorem dep (hd : H.Dep x y) : G.Dep x.val y.val := by
  rcases hd with ⟨⟨i,hx,hy⟩,hr,hw⟩|⟨l,hf⟩
  · exact .inl ⟨⟨i.val,by rw [h.issue,hx]; rfl,by rw [h.issue,hy]; rfl⟩,mt (h.res.Writes _).mpr hr,(h.res.Writes _).mp hw⟩
  · exact .inr ⟨_,(h.rf ..).mp hf⟩

private theorem com (hc : H.Com x y) : G.Com x.val y.val := by
  rcases hc with ⟨l,hf⟩|hc|⟨w,l,hf,hm,ne,hc⟩
  · exact .inl ⟨l,(h.rf ..).mp hf⟩
  · exact .inr (.inl ((h.co ..).mp hc))
  · exact .inr (.inr ⟨w.val,l,(h.rf ..).mp hf,(h.res.In ..).mp hm,mt Subtype.ext ne,(h.co ..).mp hc⟩)

private theorem scPerLoc (hs : G.ScPerLoc) : H.ScPerLoc := by
  intro S ha x loop
  let T := {e : E | ∃ u ∈ S, e = u.val}
  let f : S → T := fun x => ⟨x.val.val, x.val, x.property, rfl⟩
  refine hs T ?_ (f x) (Relation.TransGen.lift f (fun _ _ he => he.imp h.res.po.mp h.com) x x loop)
  rintro ⟨_,u,hu,rfl⟩ ⟨_,v,hv,rfl⟩
  exact (h.atomic ..).mp (ha ⟨u,hu⟩ ⟨v,hv⟩)

/-- Admission is inherited by a restriction closed under reads-from that keeps the ends of the threads its events wait
for, and what let them start (`GridsEnded`). The type of the restricted execution accounts for the other event references. -/
theorem admitted (ha : G.Admitted) 
    (hg : ∀ w t, D w → G.WaitsFor w t → G.Ended D t := by exact fun w t _ h => (no_waitsFor w t h).elim)
    (hl : ∀ w t t', D w → G.IsStart w → G.thOf w = some t' → G.InFlight t t' → G.LetsGo D t := by
      exact fun _ _ _ _ _ _ h => (no_flight _ _ h).elim) : H.Admitted := by
  have over {t} : G.Ended D t → H.Ended (fun _ => True) t := fun ⟨e,hd,he⟩ => by
    refine ⟨⟨e,hd⟩,trivial,?_⟩
    simpa only [h.res.own_iff,h.res.2.2.1,h.res.2.2.2.1,h.res.2.2.2.2.2.2] using he
  have ended : H.GridsEnded := by
    refine ⟨fun w t hw => over (hg _ t w.property ((h.waitsFor w t).mp hw)),fun w t t' hw ht hf => ?_⟩
    refine (hl _ t t' w.property ((h.isStart w).mp hw) ((h.thread w).symm.trans ht) ((h.inFlight ..).mp hf)).imp ?_ (.imp over ?_)
    · rintro ⟨e,hd,he,hc⟩
      exact ⟨⟨e,hd⟩,trivial,by simpa only [Triggers,h.res.own_iff] using he,by rw [h.cta,h.res.2.2.1]; exact hc⟩
    · intro no e _ he
      rw [h.cta,h.res.2.2.1]
      exact no _ e.property (by simpa only [Triggers,h.res.own_iff] using he)
  refine ⟨h.wf ha.wf,?_,h.waitSat ha.waitsSatisfied,ended,?_,?_,?_,h.scPerLoc ha.scPerLoc⟩
  · exact fun x hd => ha.noThinAir x.val
      (Relation.TransGen.lift Subtype.val (fun _ _ s => s.imp h.enables h.dep) _ _ hd)
  · exact fun a b hc he => ha.cohCause _ _ (h.com hc) (h.cause he)
  · exact fun x hb => ha.baseAcyclic _ (Relation.TransGen.lift Subtype.val (fun u v e => Exec.every_of_ends fun z hz => by
      rcases hz with rfl|rfl
      exacts [h.carries (e u),h.carries (e v)]) _ _ hb)
  · exact fun w l r hf hw => (h.co ..).mpr (ha.rmwAfterSource _ _ _ ((h.rf ..).mp hf) ((h.res.Writes _).mp hw))

#print axioms admitted

end Closed

end Lachesis.Exec
