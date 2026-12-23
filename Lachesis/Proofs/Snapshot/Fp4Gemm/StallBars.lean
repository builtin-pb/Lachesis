import Proofs.Snapshot.Fp4Gemm.Bars
import Proofs.Snapshot.Fp4Gemm.StallGrant

/-! # A thread stopped at a barrier lacks a thread stopped earlier

A barrier's `n`-th use closes once all its seats have made theirs. The counting argument of the mbarriers
(`Trace.Projects.matched`, `missing`) gives a stopped wait a seat that has not arrived for the same use or an earlier one; it is
stopped there or before. -/
namespace Lachesis.Fp4
open Front Static Project Warp Protocol
open Flow (Term Valuation State Took)

variable {ℓ : KLaunch} {C : Stall (ℓ.prog program)} {v : View ℓ C.runs C.H} {live : Thread ℓ → Nat} {wins : Thread ℓ → Bool}
  {t s : Thread ℓ} {i j k m n u : Nat} {r : StepOut Loc} {c : Slot} {p : Spot} {one : Bool} {e : {e // C.D e}}

/-- **A thread stopped at a barrier's wait lacks a seat's arrival for its use or an earlier one.** -/
theorem Halt.bar_behind (H : Halt C v live wins) (T : Tale v live wins) (wait : C.At t (live t) a) (hc : (tape t (wins t))[live t]? = some c) (sits : Sits one t)
    (lt : n < uses one t) (at_ : c.spot = visit one t n) : C.Joining t (live t) ∨ a = 3 ∧ ∃ s, s.1.val = t.1.val ∧ Sits one s ∧ ∃ k ≤ n, k < uses one s ∧
      C.Behind (tapes wins) s (visit one s k) 2 := by
  have more {t : Thread ℓ} (n : Nat) (sits : Sits one t) (x : Nat → Nat) : waitsMore (callAt t (visit one t n) x) := by rw [visit_call one n x sits]; rfl
  obtain ⟨c',r,hc',op,row,blocks,_,run⟩ := H.here T wait.waiting
  obtain rfl := Option.some.inj (hc.symm.trans hc')
  rw [at_] at run
  have did : Did T t (visit one t n) (live t) r := ⟨row,⟨c,hc,op,at_⟩,run,(heads (more n sits _) run (H.clean le_rfl) blocks).1⟩
  obtain ⟨mt,x,w,shape⟩ := did.use sits
  rcases H.held_at wait row (congrArg StepOut.own shape) with join | ⟨b,k,j,y,pause,pos,rfl,part,test⟩
  · exact .inl join
  obtain ⟨rfl,rfl,-⟩ : k = 1 ∧ j = 0 ∧ .acc y = Named.pass (.bar t.1.val (barId one)) x.phase w := by
    rcases k with _|_|k <;> rcases j with _|j <;> simp [Named.arrival,Named.pass] at part ⊢
    · subst part; cases test
    · exact part.symm
  refine .inr ⟨rfl,?_⟩
  have evb := Prog.ev_own (x := Named.pass (.bar t.1.val (barId one)) x.phase w) C.index.atName pos (by rw [ownAt,row,Option.bind_some,shape]; rfl)
  obtain ⟨q,hq,evq⟩ := C.prior pause pos (.inr ⟨rfl,by decide⟩) (n := 2) (l := 0) (v := Named.arrival (.bar t.1.val (barId one)) (quota one) x)
    (by rw [ownAt,row,Option.bind_some,shape]; rfl)
  have P := bars_project (one := one) T t.1.isLt
  have post : (rota one t.1.val T).Post () n t q := ⟨mem_sitting.mpr ⟨rfl,sits⟩,lt,_,c,le_rfl,hc,op,at_,by rw [H.named]; exact hq⟩
  obtain ⟨z,O,start,_⟩ := P.object () ⟨q,.inl ⟨_,_,post⟩⟩
  have fpq : C.H.fp q = [.bar t.1.val (barId one)] := by rw [Exec.fp,evq]; rfl
  have phase : x.phase = n := by
    obtain ⟨paid,_,_,rv,_⟩ := (P.matched C.admitted).atPost post
    have : C.H.rv q = x := by simp [Exec.rv,Exec.acc?,evq,Named.arrival,Op.mapR,Op.rv?]
    rw [← this,rv]
    simp [Batch.state,rota,Val.phase,BarState.phase]
  obtain ⟨k,le,s,mem,no⟩ := P.missing C.admitted O start (b := b) (n := n+1)
    (strength := .strong .acquire .cta) (v := w) (c := .past x.phase) (fun l => by
      rw [← O.exactBytes q ⟨_,_,post⟩ l,Exec.In,Exec.In,fpq,Exec.fp,evb]; rfl)
    (by rw [Exec.acc?,evb]; rfl) (.inr ⟨_,_,rfl,rfl,by rw [phase]⟩) (C.denied b pause)
  obtain ⟨cta,sits'⟩ := mem_sitting.mp mem
  have many : uses one s = uses one t := by unfold uses pair; rw [cta]
  obtain ⟨_,_,at',behind⟩ := H.late_at T (k := 2) ((visit_iff (visit_line one s k)).mpr ⟨one,sits',k,by omega,rfl⟩) (more k sits')
    (fun m r R ok => by obtain ⟨mt',a',w',rfl⟩ := (R.did ok).use sits'; exact ⟨_,rfl⟩)
    (fun m r R ⟨e,he⟩ => by obtain ⟨d,hd,op',at'⟩ := R.slot; exact no ⟨e,mem,by omega,m,d,R.le,hd,op',at',he⟩)
  exact ⟨s,cta,sits',k,by omega,by omega,at' ▸ behind⟩

end Lachesis.Fp4
