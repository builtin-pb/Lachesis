import Kernels.TopK.Memo
import Proofs.Kit.Phase

/-! # A wait at an mbarrier sees the copy that it is told of -/

namespace Lachesis.TopK
open Front Exec

variable {k : KLaunch} {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E} {Past Later : E → Prop}

/-- An access of a bulk copy whose signal an acquiring wait observes comes before what the wait reaches. -/
theorem bulk_reaches (h : G.Admitted) {w s q y : E} {t : Thread k} {r : Thread k × Nat} {k' : Nat} {fp : Fp}
    {sq : Strength Rd} {odd : Bool} {v : Val} (hb : G.IsBulk w) (hw : ∀ l ∈ G.fp w, G.space l ≠ .tmem) (hr : G.CompletedBy w s)
    (hrel : G.rel s = true) (hobs : G.Obs s q) (hs : G.MorallyStrong s q)
    (hq : G.ev q = .own t r k' (.acc ⟨fp, .read sq (.wait (.parity odd)) v⟩)) (hacq : G.acq q = true)
    (hy : G.BasePath q y) (hg : G.proxy y = .generic) : G.Cause w y := by
  classical
  have hws := hobs.writes h
  have hsq := LemSync.handoff_sync hws hrel hq hacq hobs hs
  have hbase : G.BasePath s y := (hsq.base (LemSync.not_restrictedFence_of_writes hws) (not_restrictedFence_acc hq)).trans hy
  have hpa : G.proxy w ≠ .generic := by
    obtain ⟨j, hu, hi⟩ := hb
    obtain ⟨b, hev⟩ := unitOf_some hu
    obtain ⟨c, hc, hbulk⟩ := (Option.any_eq_true _ _).mp hi
    have hbo := (obj_unit hev).symm.trans hr.1
    have hfp : (b.fp.all fun l => G.space l != .tmem) = true := by simpa [Exec.fp, hev] using hw
    rcases h : b.op.operand? with _ | (_ | _ | _ | ⟨a, ok⟩) <;> simp [Exec.proxy, hev, hbo, hc, AsyncOp.asyncProxy, hbulk, hfp, h]
  have hne : w ≠ y := fun he => hpa (he ▸ hg)
  exact .inl (.cross hne hr.reach (.inr (.inr (.inr ⟨hb, hr, .inr fun _ _ _ _ he => by simp [Writes, acc?, he] at hws⟩))) (.inl hg) hbase)

theorem sig_facts {s j : E} {fp : Fp} {tx : Int} {v : Val} (hs : G.ev s = .unit j (.signal fp (.mb 0 tx) v)) : G.Writes s ∧ G.Reads s ∧ G.fp s = fp ∧ G.obj s = true ∧ G.rel s = true ∧ G.scope? s = some .cluster ∧ G.proxy s = .generic ∧ G.address s = none ∧ G.rv s = v := by
  refine ⟨by simp [Exec.Writes, Exec.acc?, hs, Access.signal, Op.writes], by simp [Exec.Reads, Exec.acc?, hs, Access.signal, Op.reads], by simp [Exec.fp, hs, Access.signal], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Exec.obj, Exec.acc?, hs, Access.signal, Op.obj, Upd.obj]
  · simp [Exec.rel, Exec.acc?, hs, Access.signal, Op.rel]
  · simp [Exec.scope?, Exec.acc?, hs, Access.signal, Op.scope?]
  · simp [Exec.proxy, hs, Access.signal, Op.operand?, Op.obj, Upd.obj]
  · simp [Exec.address, hs, HostProgram.address]
  · simp [Exec.rv, Exec.acc?, hs, Access.signal, Op.rv?]

/-- **A wait that returned has seen the signal.** -/
theorem poll_sees (ha : G.Admitted) {fp : Fp} {cnt : MbCount} {w a q : E} {c : Nat} (hA : Armed G Past Later c fp cnt w a) {t : Thread k} {r : Thread k × Nat} {k' : Nat} {v : Val} (hne : fp ≠ [])
    (hq : G.ev q = .own t r k' (.acc ⟨fp, .read (.strong .acquire .cta) (.wait (.parity false)) v⟩)) (hl : Later q) (hcq : G.ctaOf q = c) (hq' : ∀ w l, G.rf w l q → Past w)
    (hinit : ∀ w', G.IsInit w' → (∃ l ∈ fp, G.In w' l) → (G.wv w').obj = false)
    {s j : E} {tx : Int} {v' : Val} (hs : G.ev s = .unit j (.signal fp (.mb 0 tx) v')) (hsp : Past s) : G.Obs s q ∧ G.MorallyStrong s q := by
  obtain ⟨t1, i1, v1, tx1, hae, hap, hal, hca, hwa, h⟩ := hA.arr
  obtain ⟨t0, i0, hwe⟩ := hA.ev
  obtain ⟨l0, hl0⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨hsw, hsr, hsf, hso, -, hssc, hsprox, hsadd, -⟩ := sig_facts hs
  have qf : G.Reads q ∧ G.fp q = fp ∧ G.obj q = true ∧ G.rv q = v ∧ G.scope? q = some .cta ∧ G.proxy q = .generic ∧ G.address q = none := by
    refine ⟨by simp [Exec.Reads, Exec.acc?, hq, Op.reads], by simp [Exec.fp, hq, Ev.fp], by simp [Exec.obj, Exec.acc?, hq, Op.obj, Cond.obj], by simp [Exec.rv, Exec.acc?, hq, Op.rv?], by simp [Exec.scope?, Exec.acc?, hq, Op.scope?], proxy_own hq (by simp), by simp [Exec.address, hq, HostProgram.address]⟩
  have af : G.Reads a ∧ G.Writes a ∧ G.fp a = fp ∧ G.obj a = true ∧ G.rv a = v1 ∧ G.wv a = (Upd.mbStep 1 tx1 v1).getD v1 := by
    refine ⟨by simp [Exec.Reads, Exec.acc?, hae, Op.reads], by simp [Exec.Writes, Exec.acc?, hae, Op.writes], by simp [Exec.fp, hae, Ev.fp], by simp [Exec.obj, Exec.acc?, hae, Op.obj, Upd.obj], by simp [Exec.rv, Exec.acc?, hae, Op.rv?], by simp [Exec.wv, Exec.acc?, hae, Upd.eval]⟩
  obtain ⟨hqr, hqf, hqo, hqv, hqs, hqp, hqa⟩ := qf
  obtain ⟨har, haw, haf, hao, hav, hawv⟩ := af
  have wwv : G.wv w = .mbar (MbState.fresh cnt.1) := by simp [Exec.wv, Exec.acc?, hwe]
  rcases h with ⟨-, h⟩ | ⟨s', j', v2, ij, hs', -, hsp', hcta, hws, htx, htx', h⟩
  · -- there is no signal
    exfalso
    rcases h l0 hl0 s hsp hsw (by rw [Exec.In, hsf]; exact hl0) with ⟨_, _, h⟩ | rfl | rfl
    · rw [hs] at h; cases h
    · rw [hs] at hwe; cases hwe
    · rw [hs] at hae; cases hae
  obtain rfl : s = s' := by
    rcases h l0 hl0 s hsp hsw (by rw [Exec.In, hsf]; exact hl0) with ⟨_, _, h⟩ | rfl | rfl | h
    · rw [hs] at h; cases h
    · rw [hs] at hwe; cases hwe
    · rw [hs] at hae; cases hae
    · exact h
  have hms : G.MorallyStrong s q := by
    refine ⟨.inr ⟨?_, ?_⟩, by rw [hsprox, hqp], fun _ _ => ⟨fun l => by rw [Exec.In, Exec.In, hsf, hqf], .inl (by rw [hsadd, hqa])⟩⟩
    · simp only [Exec.ScopeIncludes, hssc, Exec.cluOf]; rw [hcta, hcq]
    · simp only [Exec.ScopeIncludes, hqs]; exact hcq.trans hcta.symm
  have hsf' {e : E} (he : G.fp e = fp) : G.SameFp s e := fun l => by rw [Exec.In, Exec.In, hsf, he]
  -- a read of the word by one of its steps, or by the wait, is of one step whole
  have whole {e r : E} {l : Loc} (hr : G.obj r = true ∧ G.fp r = fp) (hp : ∀ w l, G.rf w l r → Past w) (he : G.obj e = true ∧ G.fp e = fp) (hw : G.Writes e) (hwe' : G.Cause w e) (hrf : G.rf e l r) : G.ReadsFrom e r := by
    have at_ {x} (hx : G.obj x = true ∧ G.fp x = fp) : G.AtomicWith x r := .inr ⟨hx.1, hr.1, fun l => by rw [Exec.In, Exec.In, hx.2, hr.2]⟩
    refine ha.readsFrom hrf (at_ he) fun v l' hv => ?_
    obtain ⟨h1, -, h2, h3⟩ := ha.wf.rf_wf v l' r hv
    have hl' : l' ∈ fp := by rw [Exec.In, hr.2] at h3; exact h3
    rcases h l' hl' v (hp v l' hv) h1 h2 with hi | e1 | e1 | e1
    · exact .inl hi
    · exact .inr (.inr (e1 ▸ ha.co_of_cause (e1 ▸ h1) hw ⟨l', e1 ▸ h2, by rw [Exec.In, he.2]; exact hl'⟩ (fun e2 => by
        have := he.1; rw [← e2] at this; simp [Exec.obj, Exec.acc?, hwe, Op.obj] at this) hwe'))
    · exact .inr (.inl (e1 ▸ at_ ⟨hao, haf⟩))
    · exact .inr (.inl (e1 ▸ at_ ⟨hso, hsf⟩))
  -- the wait's value comes from a write that made the phase odd
  have hans := ha.blocks_answers hq rfl
  have odd {x : Val} (hx : (Cond.parity false).eval x = some true) : ∃ st, x = .mbar st ∧ st.phase % 2 = 1 := by
    cases x <;> simp [Cond.eval] at hx
    exact ⟨_, rfl, by omega⟩
  obtain ⟨st, hst, hph⟩ := odd (x := v) (by simpa [Op.answers] using hans)
  have hret := ha.wf.rv_wf q hqr
  obtain ⟨w1, l1, hrf1, hv1⟩ := hret.object_source (by rw [hqv, hst]; rfl)
  rw [hqv, hst] at hv1
  obtain ⟨hw1w, -, hw1l, hql⟩ := ha.wf.rf_wf w1 l1 q hrf1
  have hl1 : l1 ∈ fp := by rw [Exec.In, hqf] at hql; exact hql
  have oq : G.AtomicWith s q := .inr ⟨hso, hqo, hsf' hqf⟩
  rcases h l1 hl1 w1 (hq' w1 l1 hrf1) hw1w hw1l with hi | rfl | rfl | rfl
  · have := hinit w1 hi ⟨l1, hl1, hw1l⟩; rw [hv1] at this; cases this
  · rw [wwv] at hv1; cases hv1; simp [MbState.fresh] at hph
  · -- the arrival made it so, after the signal
    have hv1' : ∃ st0, v1 = .mbar st0 := by
      cases v1 <;> simp [hawv, Upd.mbStep] at hv1
      exact ⟨_, rfl⟩
    obtain ⟨st0, rfl⟩ := hv1'
    obtain ⟨w2, l2, hrf2, hv2⟩ := (ha.wf.rv_wf w1 har).object_source (by rw [hav]; rfl)
    rw [hav] at hv2
    obtain ⟨hw2w, -, hw2l, hal2⟩ := ha.wf.rf_wf w2 l2 w1 hrf2
    have hl2 : l2 ∈ fp := by rw [Exec.In, haf] at hal2; exact hal2
    rcases h l2 hl2 w2 (hA.src w2 l2 hrf2) hw2w hw2l with hi | rfl | rfl | rfl
    · have := hinit w2 hi ⟨l2, hl2, hw2l⟩; rw [hv2] at this; cases this
    · exfalso
      rw [wwv] at hv2; cases hv2
      rw [hawv, hA.one] at hv1
      have h1 : ¬(tx1 = 0) := by omega
      simp [Upd.mbStep, MbState.fresh, MbState.step, MbState.txOk, h1] at hv1
      split at hv1
      · simp at hv1; subst hv1; simp at hph
      · simp at hv1; subst hv1; simp at hph
    · exact (ha.rf_self hrf2 (not_init_own hae)).elim
    · exact ⟨.inr ⟨.tail (.single ⟨whole ⟨hao, haf⟩ hA.src ⟨hso, hsf⟩ hsw hws hrf2, .inr ⟨hso, hao, hsf' haf⟩⟩) ⟨whole ⟨hqo, hqf⟩ hq' ⟨hao, haf⟩ haw hwa hrf1, .inr ⟨hao, hqo, fun l => by rw [Exec.In, Exec.In, haf, hqf]⟩⟩, hms⟩, hms⟩
  · exact ⟨.inr ⟨.single ⟨whole ⟨hqo, hqf⟩ hq' ⟨hso, hsf⟩ hsw hws hrf1, oq⟩, hms⟩, hms⟩
end Lachesis.TopK
