import Proofs.Snapshot.Fp8Gemm.Ends.Reading

/-! # The pair's Tensor Memory and hand-over byte are used while both CTAs live

The leader's allocation grants the follower's cells too, and the follower's own allocating lane, which waits for the
hand-over byte, carries the grant on to its exit. The follower's read and write of that byte, in the leader's shared
memory, come before its farewell, a release that the leader acquires before it ends. -/
namespace Lachesis.Gemm.Ends
open Front Project Flow Traffic Reader Iterations Prologue
open Inputs (group lead Sender)

set_option maxRecDepth 64000

variable {ℓ : KLaunch} {a b c : Nat} {E : Type} {h : Host ℓ program a b c}
  {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {v : View h runs G} (D : Done v)
  {u : Fin ℓ.nctas} {x : Actor} {home row col i j k : Nat} {t : Thread ℓ} {e f q y : E} {win : Nat → Nat → Fin 32} {ev : Ev Loc} {r : Fin 4}
local notation "T" => place h u

/-- `y` is done by a thread of `home`'s cluster past the cluster barrier. -/
def Near (v : View h runs G) (home : Nat) (y : E) : Prop :=
  ∃ (t : Thread ℓ) (i k : Nat) (f : E) (ev : Ev Loc), G.ev f = .own t (t,i) k ev ∧ (y = f ∨ G.issueOf y = some f) ∧ 372 ≤ ((v.run t).st i).pc ∧
    ℓ.clusters.clu home = ℓ.clusters.clu t.1

/-- `y` comes before an exit of CTA `c`. -/
def Ended (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) (c : Nat) (y : E) : Prop := ∃ e, G.IsExit e ∧ G.ctaOf e = c ∧ G.BaseOrBefore y e

/-- A lane's farewell to the leader is a release within the cluster. -/
theorem parting (D : Done v) (live : k < (runs t).length) (pc : ((v.run t).st k).pc = 1065) (name : v.name e = .own t k 0 0) :
    ∃ z, G.ev e = .own t (t,k) 0 (.acc ⟨bytes (Grant.mate ℓ t.1) 336 8,.rmw (.strong (.relaxed,.release) .cluster) (.mb 1 0) (some .ret) z⟩) := by
  have ok := D.real t (List.getElem?_eq_getElem live)
  obtain ⟨⟨y,w⟩,step⟩ := Flow.took (by rw [pc]; exact Accum.ends.2.1) rfl ok.fault ok
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨_,_,_,_,_,_,_,_,_,_,eq,_⟩ := step
  obtain ⟨o,z,row⟩ := Accum.close_row live.le (.inl pc) (List.getElem?_eq_getElem live)
  refine ⟨z,v.index.own name (List.getElem?_eq_getElem live) ?_⟩
  have same := eq.trans row
  simp only [StepOut.mk.injEq,List.cons.injEq,Ev.acc.injEq,Access.mk.injEq,Op.rmw.injEq,Strength.strong.injEq,Prod.mk.injEq] at same
  obtain rfl : Wr.release = o := by grind
  rw [row]; rfl

include D

/-- What reaches a thread's wait reaches its CTA's exit. -/
theorem Done.reaching (path : G.BaseCause y q) (hq : G.ev q = .own t (t,k) i ev) (blocks : G.blocks q)
    (plain : G.tcgen05 q = false) : Ended G t.1.val y := by
  obtain ⟨e,exit,cta,_,po⟩ := D.waited hq blocks
  obtain ⟨_,_,_,he⟩ := id exit
  have last := (Exec.CausalPo.ordinary po plain (by rw [Exec.tcgen05,he])).base
  exact ⟨e,exit,cta,.inl (path.path last)⟩

/-- Every MMA lane of a cluster that ran waits for the other CTA's farewell before it frees. -/
theorem Done.farewell (some : ∀ x, runs (T x) ≠ []) (hx : x.1.2 = 0) : ∃ k q z, k < (runs (T x)).length ∧ ((v.run (T x)).st k).pc = 1071 ∧
    v.name q = .own (T x) k 1 0 ∧ G.ev q = .own (T x) (T x,k) 1 (.acc ⟨bytes (T x).1 336 8,.read (.strong .acquire .cluster) (.wait (.parity (1%2 == 0))) z⟩) := by
  have role : View.assigned (T x) .mma := Accum.role_mma hx
  obtain ⟨k,_,live,pc⟩ := D.pass (some _) (D.closed role (some _)) (D.left role (some _)) ways.1 (by decide)
  obtain ⟨q,z,pos,hq⟩ := D.polled live (Accum.close_poll live.le pc)
  exact ⟨k,q,z,live,pc,pos,hq⟩

/-- **What reaches a cell is its CTA's own, or is made within its CTA's life.** -/
theorem Done.cell (F : Cells.Full v win) (teams : ∀ u, Accum.Team v u win) (mem : G.IsMemOp y) (ni : ¬G.IsInit y)
    (at_ : G.In y (.cell home row col)) : G.originCta y = home ∨ Near v home y ∧ Ended G home y := by
  obtain ⟨u,rfl,n,acc⟩ := Cells.cover F at_ mem ni
  cases acc with
  | @grant t k _ _ pair even zero live pc _ hy =>
    rcases pair with same|other
    · left; rw [Exec.originCta,hy,← same]; exact v.cta_own hy
    refine .inr ⟨⟨t,k,_,_,_,hy,.inl rfl,by omega,(Cells.together h (.inr other)).symm⟩,?_⟩
    obtain ⟨x,hx⟩ := place_covers (u := u) h (t := Grant.allocator h u) rfl
    have zero' : x.1.2 = 0 := Fin.ext (by rw [← place_warp h u x,hx]; simp [Grant.allocator])
    have some := D.peers (u := u) (Cells.together h (.inr other)) (by rintro no; rw [no] at live; simp at live)
    obtain ⟨k',q,z,live',pc',_,hq⟩ := D.farewell some zero'
    rw [hx] at live' pc' hq
    obtain ⟨W,O⟩ := Shared.Whole.grant D.toWhole
    exact D.reaching (Grant.joined v W O (t' := Grant.allocator h u) zero rfl even (.inr (by rw [other]; exact (Grant.mate_spec h u.isLt).2.2.1.symm)) pc live hy (by decide)
      hq live' (by omega) (by omega)) hq (by rw [Exec.blocks,Exec.acc?,hq]; rfl) (by rw [Exec.tcgen05,hq])
  | @mul t p i k q _ g z lead yes ev site two here turn issue hy fp kind =>
    have late : 372 ≤ p := by
      simp only [Defined.Mma.factors,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at site; omega
    refine .inr ⟨⟨t,k,_,_,_,issue.2,.inr (by rw [Exec.issueOf,hy]),by rw [ev.line]; exact late,(Cells.together h lead.pair).symm⟩,?_⟩
    have low := h.rank_lt u
    have self : ℓ.clusters.cta u (⟨ℓ.clusters.rank u,low⟩ : Fin 4) = u.val := Clusters.cta_rank h.admits.tiles u.isLt u.isLt rfl
    obtain ⟨x,rfl⟩ := place_covers h (Cells.together h lead.pair)
    have rank := Gemm.place_rank h u x
    have half := Accum.paired_iff.mp lead.pair
    have even := lead.lead
    have sent : Sender u win (Inputs.lead (Inputs.group ⟨ℓ.clusters.rank u,low⟩)) (place h u x) :=
      ⟨local_to h u x,by rw [rank] at even ⊢; simp only [Inputs.lead,Inputs.group]; omega,yes⟩
    have role : View.assigned (place h u x) .mma := Accum.role_mma (Fin.ext (by rw [← place_warp h u x]; exact lead.warp))
    refine self ▸ D.seen (D.worked (teams u) sent role issue.2 rfl ((v.grows _).monotone (Nat.zero_le _) |>.trans ev.visit.lo)
      (ev.visit.hi.trans_le ((v.grows _).monotone (by have := ev.visit.bound; omega))) (by rw [ev.line]; exact Cells.small_mul site)
      (by rw [Exec.issueOf,hy]) (Cells.mul_facts hy (kind.imp_right fun q => q.1)) ?_)
    rintro ⟨rd,wr⟩
    rcases kind with ⟨_,op⟩|⟨⟨_,op⟩,_⟩
    · simp [Exec.Reads,Exec.acc?,hy,op,Op.reads] at rd
    simp [Exec.Writes,Exec.acc?,hy,op,Op.writes] at wr
  | @load t p i k _ g _ cta _ _ _ _ _ issue hy => left; rw [Exec.originCta,hy,← cta]; exact v.cta_own issue.2
  | @free t k _ _ cta _ _ _ _ hy => left; rw [Exec.originCta,hy,← cta]; exact v.cta_own hy

/-- **What reaches a hand-over byte is its CTA's own, or is made within its CTA's life.** -/
theorem Done.hand (F : Cells.Full v win) (mem : G.IsMemOp y) (ni : ¬G.IsInit y) (at_ : G.In y (.hand home)) :
    G.originCta y = home ∨ Near v home y ∧ Ended G home y := by
  obtain ⟨t,k,o,row,st⟩ := v.index.standing at_ mem ni
  obtain ⟨w,hit⟩ := st.touch
  obtain ⟨op,site,which,run⟩ := Grant.located v (l := .hand home) rfl row hit
  have no := Project.Tensor.handed hit run
  have pc : ((v.run t).st k).pc = 813 := by cases which <;> first | contradiction | assumption
  obtain ⟨W,O⟩ := Shared.Whole.grant D.toWhole
  have live := (List.getElem?_eq_some_iff.mp row).1
  obtain ⟨sg,x,zero,_,hy,hm,stage,_⟩ := Grant.allocated v W row pc st.record at_ (by simp)
  have parts : home = t.1.val ∨ home = Grant.mate ℓ t.1 ∧ ℓ.clusters.rank t.1 % 2 = 1 ∧
      ((∃ c z, x = .acc ⟨[.hand (Grant.mate ℓ t.1)],.read (.strong .relaxed .cluster) (.wait c) z⟩) ∨
        x = .acc ⟨[.hand (Grant.mate ℓ t.1)],.write (.strong .relaxed .cluster) 0⟩) := by
    cases stage <;> rename_i is <;> obtain rfl := List.mem_singleton.mp is <;>
      simp [Ev.fp,Gemm.bytes,Project.Dynamic.bytes] at hm <;> first
        | exact .inl hm
        | exact .inr ⟨hm,by assumption,.inl ⟨_,_,rfl⟩⟩
        | exact .inr ⟨hm,by assumption,.inr rfl⟩
  rcases parts with rfl|⟨rfl,odd,shape⟩
  · left; rw [Exec.originCta,hy]; exact v.cta_own hy
  obtain ⟨small,rank,back,parity⟩ := Grant.mate_spec h t.1.isLt
  refine .inr ⟨⟨t,k,_,_,_,hy,.inl rfl,by omega,Cells.together h (u := t.1) (w := ⟨Grant.mate ℓ t.1,small⟩) (.inr rfl)⟩,?_⟩
  obtain ⟨x,hx⟩ := place_covers (u := t.1) h (t := Grant.allocator h ⟨Grant.mate ℓ t.1,small⟩) (Cells.together h (.inr rfl))
  have some := D.peers (u := t.1) (t := t) rfl (by rintro no; rw [no] at live; simp at live)
  obtain ⟨k',q,z,live',pc',pos,hq⟩ := D.farewell some (x := x) (Fin.ext (by rw [← place_warp h t.1 x,hx]; simp [Grant.allocator]))
  rw [hx] at live' pc' pos hq
  obtain ⟨n,e,ln,pn,name',obs⟩ := F.rings.close (by simp [Grant.allocator]) live' pc' pos t back.symm (by omega)
  rw [ite_eq_right (by omega)] at pn
  obtain ⟨z2,he⟩ := parting D ln pn name'
  have after : k < n := by
    by_contra! ge
    have := (v.run t).past_head Grant.single (by rw [pn]; decide) ge live.le
    omega
  have po := v.index.part.events.order hy he (.inl after)
  have ordinary : G.tcgen05 y = false := by
    rcases shape with ⟨_,_,eq⟩|eq <;> cases eq <;> rw [Exec.tcgen05,hy]
  have clu : G.cluOf e = G.cluOf q := by
    obtain ⟨_,_,_,_,_,_,cl,_⟩ := v.index.part.events
    rw [Exec.cluOf,Exec.cluOf,v.cta_own he,v.cta_own hq,cl]
    exact (Cells.together h (u := t.1) (w := ⟨Grant.mate ℓ t.1,small⟩) (.inr rfl)).symm
  have sync : G.Sync e q := by
    have moral : G.MorallyStrong e q := .of_acc he hq (.inr ⟨?_,?_⟩)
    · exact LemSync.handoff_sync (by rw [Exec.Writes,Exec.acc?,he]; rfl) (by rw [Exec.rel,Exec.acc?,he]; rfl) hq
        (by rw [Exec.acq,Exec.acc?,hq]; rfl) obs moral
    · rw [Exec.ScopeIncludes,show G.scope? e = Option.some .cluster by simp [Exec.scope?,Exec.acc?,he,Op.scope?,Op.mapR]]; exact clu
    rw [Exec.ScopeIncludes,show G.scope? q = Option.some .cluster by simp [Exec.scope?,Exec.acc?,hq,Op.scope?,Op.mapR]]; exact clu.symm
  exact D.reaching (Exec.BasePath.reach (.trans (Exec.CausalPo.ordinary po ordinary (by rw [Exec.tcgen05,he])).base
    (sync.base (Exec.not_restrictedFence_acc he) (Exec.not_restrictedFence_acc hq)))) hq (by rw [Exec.blocks,Exec.acc?,hq]; rfl) (by rw [Exec.tcgen05,hq])

end Lachesis.Gemm.Ends
