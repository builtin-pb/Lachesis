import Proofs.Kit.Matrix.Handoff

/-! # Two CTAs sharing the backward tile

All line numbers refer to the edited `kernel.ptx`. The barrier history supplies
observations. We keep the path of a reported access separate from a path that
can carry every earlier access (`BasePath`). S:7237–44 allows the former alone
at a completion. S:7162–65 gives the latter from a release fence.
-/

namespace Lachesis.Backward
open Exec

variable {I : Ids} {E : Type} {G : Exec I E} {x y z f i s q a b : E}

/-- Both the restricted fence before a relaxed cluster arrival and the unrestricted
fence before a commit can head a pattern. Scope is checked between the fence
and the blocking read, even when the signal lands on another CTA. -/
private theorem cluster_sync {t r k F u r' k' fp c v}
    (hf : G.ev f = .own t r k (.fence F)) (sc : G.scope? f = some .cluster)
    (hq : G.ev q = .own u r' k' (.acc ⟨fp, .read (.strong .acquire .cluster) (.wait c) v⟩))
    (hc : G.cluOf f = G.cluOf q) (pat : G.RelPattern f s) (obs : G.Obs s q) :
    G.Sync f q := by
  have sq : G.scope? q = some .cluster := by
    simp [Exec.scope?, Exec.acc?, hq, Op.mapR, Op.scope?]
  have ac : G.AcqPattern q q :=
    ⟨heads_own hq rfl (fun _ => rfl), by simp [Exec.acq, Exec.acc?, hq, Op.mapR, Op.acq], .inl rfl⟩
  refine ⟨.inr ⟨s, q, pat, obs, ac⟩, ⟨.inr ⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · simpa only [Exec.ScopeIncludes, sc] using hc
  · simpa only [Exec.ScopeIncludes, sq] using hc.symm
  · rw [proxy_own hf, proxy_own hq]
  · intro h
    simp [Exec.IsMemOp, Exec.Reads, Exec.Writes, Exec.acc?, hf] at h
  · rintro rfl
    exact nomatch hf.symm.trans hq

/-- At 167–169 one fence covers every earlier initialization by this lane.
Only that class crosses. Continue by `BaseCause.path` to a thread access,
or to the issue for `MbarInitSignal` (D-INIT). -/
theorem cluster_init {t r k fp n r' k' u r'' k'' l count v}
    (hz : G.ev z = .own t r k (.acc ⟨fp, .fresh n⟩))
    (hf : G.ev f = .own t r' k' (.fence (.restricted .mbarInit)))
    (hq : G.ev q = .own u r'' k'' (.acc ⟨[l], .read (.strong .acquire .cluster) (.wait (.reached count)) v⟩))
    (hzf : G.po z f) (hfs : G.po f s) (strong : G.strong s)
    (hc : G.cluOf f = G.cluOf q) (obs : G.Obs s q) : G.BaseCause z q := by
  have pat : G.RelPattern f s := ⟨by simp [Exec.rel, hf],
    .inr ⟨strong, .inl ⟨hfs, .inl (by simp [Exec.Writes, Exec.acc?, hf])⟩⟩⟩
  have sync := cluster_sync hf (by simp [Exec.scope?, hf]) hq hc pat obs
  have step : G.CausalPo z f :=
    .ordinary hzf (by simp [Exec.tcgen05, hz]) (by simp [Exec.tcgen05, hf])
  refine ⟨z, .refl, .tail (.tail .refl (.inl step)) (.inr (.inl ⟨sync, ?_, ?_⟩))⟩
  · simp only [Exec.Restricts, hf]
    exact ⟨⟨_, _, _, _, _, hz⟩, hzf⟩
  · simp only [Exec.Restricts, hq]

/-- A vote from the resident CTA can publish a particular local access.
The acquire may be on another CTA. The restricted release carries only
accesses with the indicated footprint (S:7157–65,27052–54). -/
theorem local_release {t r k u r' k' fp c v}
    (hf : G.ev f = .own t r k (.fence (.restricted (.sharedCta false))))
    (hq : G.ev q = .own u r' k' (.acc ⟨fp, .read (.strong .acquire .cluster) (.wait c) v⟩))
    (hfs : G.po f s) (strong : G.strong s)
    (hc : G.cluOf f = G.cluOf q) (obs : G.Obs s q)
    (mem : G.IsMemOp x) (home : ∀ l, G.In x l → G.space l = .shared ∧ G.home l = G.ctaOf f) :
    G.Along x f q := by
  have pat : G.RelPattern f s := ⟨by simp [Exec.rel, hf],
    .inr ⟨strong, .inl ⟨hfs, .inl (by simp [Exec.Writes, Exec.acc?, hf])⟩⟩⟩
  have sync := cluster_sync hf (by simp [Exec.scope?, hf]) hq hc pat obs
  refine .single (.inr (.inl ⟨sync, ?_, ?_⟩))
  · simp only [Exec.Restricts, hf]
    exact ⟨mem, home⟩
  · simp only [Exec.Restricts, hq]

/-- A blocking acquire precedes even the signals of subsequent issues in
execution precedence. Use after the cluster rendezvous for the near end
of a peer lifetime, and between phases for the no-skipped-wait rule. -/
theorem wait_before_unit (hb : G.blocks q) (ha : G.acq q)
    (hp : G.po q i) (hx : G.issueOf x = some i) : G.Before q x :=
  .tail (.single (.inl (.inl ⟨.inl hb, hp, .inl ha⟩))) (.inl (.inr (.inl hx)))

/-- Either access of a bulk copy reaches the wait that hears its complete-tx.
For K and V the wait is 900 or 1004. For the exchange it is 216. -/
theorem copy_heard {fp tx v} (h : G.Admitted) (hx : G.IssueEdge i x)
    (hs : G.ev s = .unit i (.signal fp (.mb 0 tx) v))
    (heard : G.Obs s q ∧ G.Sync s q) : G.ReportedTo x q := by
  refine ⟨s, ⟨hx.1, .inl ⟨⟨i, hx.2, ?_⟩, ?_⟩⟩, Obs.path h heard.1 heard.2⟩
  · simp [Exec.issueOf, hs]
  · simp [Exec.obj, Exec.acc?, hs, Access.signal, Op.obj, Upd.obj]

/-- A relaxed arrival on +72, +88 or +152 after a before-fence carries
a Tensor Memory access to the leader's after-fence (S:41254–65). The
same fact covers the warp rendezvous before the elected lane relays it. -/
theorem tensor_relay {g : E} (h : G.BaseCause x f)
    (ht : ∃ l, G.In x l ∧ G.space l = .tmem) (hf : G.tcBeforeFence f)
    (hp : G.po f a) (obs : G.Obs a q) (hb : G.blocks q)
    (hq : G.po q g) (hg : G.tcAfterFence g) : G.BaseCause x g := by
  have hs : G.TcSync f g := ⟨hf, hg, a, q, .inr hp, obs, hb, hq⟩
  obtain ⟨s, h1, h2⟩ := h
  exact ⟨s, h1, h2.tail (.inr (.inr (.inl ⟨hs, ht⟩)))⟩

/-- The two accesses of one shared byte use the same asynchronous proxy in
its home CTA (D-PLACE), even if a different CTA issued one of them. -/
theorem shared_async {c : I.Cta}
    (h : G.ReportedTo x i) (hy : G.IssueEdge i y)
    (hne : x ≠ y) (ho : G.Overlap x y)
    (px : G.proxy x = .async) (py : G.proxy y = .async)
    (mx : ∀ l, G.In x l → G.space l = .shared ∧ G.home l = c)
    (my : ∀ l, G.In y l → G.space l = .shared ∧ G.home l = c)
    (lone : ∀ l, G.space l = .shared → I.Lone l := by intros; infer_instance)
    (ad : G.address x = G.address y := by simp) : G.Cause x y := by
  obtain ⟨_, hx, hy'⟩ := ho
  have cx := ctaOf_shared px mx (List.ne_nil_of_mem hx) fun l hl => lone l (mx l hl).1
  have cy := ctaOf_shared py my (List.ne_nil_of_mem hy') fun l hl => lone l (my l hl).1
  exact .inl ((h.base hy.1 hy.2).one_proxy hne (px.trans py.symm) (.inr (cx.trans cy.symm)) ad)

/-- The lane issuing the copy fences at 3433 after the writers meet at
3418. On reuse the writers fence at 3303 after +104 and at 3500 after
+112 and +328. The CTA owns the bytes even for a peer-issued access. -/
theorem shared_cross {t r k}
    (hf : G.ev f = .own t r k (.fence (.proxy (.sp .shared))))
    (h1 : G.BaseCause x f) (h2 : G.BasePath f y)
    (hne : x ≠ y) (ho : G.Overlap x y)
    (hx : G.proxy x = .generic ∨ G.proxy x = .async ∧
      ∀ l, G.In x l → G.space l = .shared ∧ G.home l = G.ctaOf f)
    (hy : G.proxy y = .generic ∨ G.proxy y = .async ∧
      ∀ l, G.In y l → G.space l = .shared ∧ G.home l = G.ctaOf f)
    (lone : ∀ l, G.space l = .shared → I.Lone l := by intros; infer_instance)
    (ad : G.address x = G.address y := by simp) : G.Cause x y := by
  obtain ⟨l, lx, ly⟩ := ho
  have fence {e : E} (he : G.In e l) (p : G.proxy e = .async ∧
      ∀ b, G.In e b → G.space b = .shared ∧ G.home b = G.ctaOf f) : G.ProxyFence f f e :=
    .shared hf p.1 (ctaOf_shared p.1 p.2 (List.ne_nil_of_mem he) fun b hb => lone b (p.2 b hb).1) p.2
  exact .inl (.cross hne h1 (hx.elim .inl fun h => .inr (.inl (fence lx h)))
    (hy.imp_right (fence ly)) h2 ad)

end Lachesis.Backward
