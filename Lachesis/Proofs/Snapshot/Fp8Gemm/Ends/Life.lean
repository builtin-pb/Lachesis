import Proofs.Snapshot.Fp8Gemm.Output.Staging
import Proofs.Kit.Barriers.Wait.Minimal

/-! # A CTA lives from its arrival at the cluster barrier to its exit

Every thread of a cluster arrives at the prologue's cluster barrier, and no thread passes it before they all have. So
whatever a thread does past the barrier comes after an event of each CTA of its cluster. A thread that ran to its end
exits after each of its waits, so whatever a wait has seen comes before an exit of the waiting thread's CTA. -/
namespace Lachesis.Gemm.Ends
open Front Project Flow Prologue Output

variable {ℓ : KLaunch} {a b c : Nat} {E : Type} {h : Host ℓ program a b c}
  {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {v : View h runs G}
  {t s : Thread ℓ} {i k : Nat} {e f q y : E} {ev : Ev Loc}

/-- **What a thread does or issues past the cluster barrier comes after an event of every CTA of its cluster.** -/
theorem started (w : Whole v) (same : ℓ.clusters.clu s.1 = ℓ.clusters.clu t.1) (hf : G.ev f = .own t (t,i) k ev)
    (late : 372 ≤ ((v.run t).st i).pc) (kind : y = f ∨ G.issueOf y = some f) :
    ∃ o, G.IsThread o ∧ G.ctaOf o = s.1.val ∧ G.Before o y := by
  obtain ⟨win,elections⟩ := Warp.issued_winners v.issued v.met
  have part := v.index.part
  have hx := part.events
  choose pp jj mm path using Prologue.round v (win := win) elections
  obtain ⟨i',_,_,_,eq,_,row,_⟩ := located_own v.index.atName hf
  cases eq
  have live := (List.getElem?_eq_some_iff.mp row).1
  have past : jj t < i := (path t).acquire.passed live.le late
  obtain ⟨z,hz⟩ := (path t).doneAt (past.trans live)
  obtain ⟨q,_,hq⟩ := w.event hz
  change G.ev q = .own t (t,jj t) 2 (.acc ⟨[((ℓ.prog program).env t).round 0],
      .read (.strong .acquire .cluster) (.wait (.reached ((ℓ.prog program).env t).cluSize)) z⟩) at hq
  obtain ⟨o,_,_,ho,_,before,_⟩ := Project.Cluster.gather (x := v.run) (m := 0) h.admits
    v.index v.issued v.admitted (fun t => pp t + 1)
    (fun u _ lt _ _ _ site => (path u).unique lt site) same hq
  have wait : G.IsWait q := .inl (by rw [Exec.blocks,Exec.acc?,hq]; rfl)
  have go : G.Before o f := before.tail (.inl (.inl ⟨wait,hx.order hq hf (.inl past),.inl (by rw [Exec.acq,Exec.acc?,hq]; rfl)⟩))
  refine ⟨o,⟨_,_,_,_,ho⟩,hx.own_cta ho,?_⟩
  rcases kind with rfl|issued
  · exact go
  exact go.tail (.inl (.inr (.inl issued)))

section
set_option maxRecDepth 64000
set_option maxHeartbeats 4000000
/-- Only an exit leaves the code. -/
theorem closed : program.body.zipIdx.all (fun (l,p) => l == (none,.exit) ||
    (after none program.body.length p l.1 l.2).all (· < program.body.length)) = true := by by_reduction
end

/-- The last record of a thread that ran to its end is an exit. -/
theorem last_exit (sch : (ℓ.prog program).Scheduled runs) (done : (ℓ.prog program).Complete runs) (some : runs t ≠ []) :
    ∃ k, (runs t).length = k+1 ∧ (runs t)[k]? = Option.some ⟨[[.exit]],[]⟩ := by
  obtain ⟨z,run,gone⟩ := done t
  replace gone : Exited ((ℓ.prog program).env t) z := gone.resolve_right fun ⟨_,_,no⟩ => some ((sch.2.2 _ _ _ no).2 t rfl)
  obtain ⟨x,rfl⟩ := Flow.of_run run
  have pos : 0 < (runs t).length := List.length_pos_iff.mpr some
  obtain ⟨k,len⟩ : ∃ k, (runs t).length = k+1 := ⟨(runs t).length-1,by omega⟩
  refine ⟨k,len,?_⟩
  have row := List.getElem?_eq_getElem (show k < (runs t).length by omega)
  have step := x.step row
  rw [len] at gone
  obtain ⟨_,g,op,site,facts⟩ := Warp.stepFacts step
  have line : program.body[(x.st k).pc]? = Option.some (g,op) := site
  have ok := List.all_eq_true.mp closed ((g,op),(x.st k).pc) (List.mk_mem_zipIdx_iff_getElem?.2 line)
  simp only [Bool.or_eq_true,beq_iff_eq] at ok
  rcases ok with eq|inside
  · cases eq
    rw [row,(valid_exit site step).1]
  exfalso
  have clean : (x.st (k+1)).fault = false := len ▸ x.until_exit (by rw [len]; exact gone)
  have := List.all_eq_true.mp inside _ (Valid.after step site clean (fun _ no => by cases no))
  have out := List.getElem?_eq_none_iff.mp (show program.body[(x.st (k+1)).pc]? = none from gone)
  simp at this
  omega

/-- The view of a complete execution. -/
structure Done (v : View h runs G) : Prop extends Whole v where
  comp : (ℓ.prog program).Complete runs
  gone : ∀ t, Exited ((ℓ.prog program).env t) ((v.run t).st (runs t).length) ∨ ∃ s i, (ℓ.prog program).Cancels runs s i (ℓ.clusters.clu t.1)

variable (D : Done v)
include D

/-- Where one thread of a cluster ran, all did, to their ends. -/
theorem Done.ran (same : ℓ.clusters.clu s.1 = ℓ.clusters.clu t.1) (some : runs t ≠ []) :
    Exited ((ℓ.prog program).env s) ((v.run s).st (runs s).length) :=
  (D.gone s).resolve_right fun ⟨_,_,no⟩ => some ((D.sch.2.2 _ _ _ no).2 t same.symm)

/-- **A thread's waits come before its CTA's exit.** -/
theorem Done.waited
    (hq : G.ev q = .own t (t,i) k ev) (blocks : G.blocks q) : ∃ e, G.IsExit e ∧ G.ctaOf e = t.1.val ∧ G.Before q e ∧ G.po q e := by
  obtain ⟨i',_,_,_,eq,_,row,hs,hm⟩ := located_own v.index.atName hq
  cases eq
  have live := (List.getElem?_eq_some_iff.mp row).1
  obtain ⟨n,len,last⟩ := last_exit D.sch D.comp (t := t) (by rintro no; rw [no] at live; cases live)
  obtain ⟨e,_,he⟩ := D.toWhole.event (t := t) (i := n) (k := 0) (m := 0) (ev := .exit) (by rw [ownAt,last]; rfl)
  have lt : i < n := by
    by_contra! ge
    obtain rfl : i = n := by omega
    cases row.symm.trans last
    obtain ⟨rfl⟩ : k = 0 := by cases k <;> simp at hs ⊢
    cases Option.some.inj hs
    cases List.mem_singleton.mp (List.mem_of_getElem? hm)
    simp [Exec.blocks,Exec.acc?,hq] at blocks
  have po := v.index.part.events.order hq he (.inl lt)
  refine ⟨e,⟨_,_,_,he⟩,v.index.part.events.own_cta he,.single (.inl (.inl ⟨.inl blocks,po,.inr ⟨.inr (.inr (.inr ⟨_,_,_,he⟩)),
    .inr (.inl fun no => ?_)⟩⟩)),po⟩
  exact absurd no.1 (by simp [Exec.Writes,Exec.acc?,he])

/-- `y` comes before a wait of CTA `c`. -/
def Seen (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) (c : Nat) (y : E) : Prop :=
  ∃ q t k st ev, G.ev q = .own t (t,k) st ev ∧ G.blocks q ∧ t.1.val = c ∧ G.Before y q

theorem Done.seen {c : Nat} (at_ : Seen G c y) : ∃ e, G.IsExit e ∧ G.ctaOf e = c ∧ G.BaseOrBefore y e := by
  obtain ⟨q,t,k,st,ev,hq,blocks,rfl,before⟩ := at_
  obtain ⟨e,exit,cta,after,_⟩ := D.waited hq blocks
  exact ⟨e,exit,cta,.inr (before.trans after)⟩

omit D in
theorem Seen.of {c : Nat} (at_ : Seen G c f) (before : G.Before y f) : Seen G c y := by
  obtain ⟨q,t,k,st,ev,hq,blocks,cta,after⟩ := at_
  exact ⟨q,t,k,st,ev,hq,blocks,cta,before.trans after⟩

end Lachesis.Gemm.Ends
