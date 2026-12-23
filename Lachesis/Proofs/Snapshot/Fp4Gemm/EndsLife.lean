import Proofs.Snapshot.Fp4Gemm.Ring
import Proofs.Snapshot.Fp4Gemm.Objects

/-! # A CTA lives from the cluster barrier to its last wait

In a complete execution every thread makes all the calls of its tape, the last of them its exit (`Done`). What a thread does past
the cluster barrier comes after an event of each CTA of its pair (`Did.started`). What a wait has seen comes before an exit of the
waiting thread's CTA (`Seen`), and every payment is waited for in the word's own CTA (`Pays.awaited`, `Done.paid`). -/
namespace Lachesis.Fp4
open Front Static Project Warp Protocol
open Flow (Term Valuation State Took)

variable {ℓ : KLaunch} {E : Type} {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {v : View ℓ runs G} {wins : Thread ℓ → Bool} {T : Tale v (fun t => (runs t).length) wins} {t t' s : Thread ℓ} {win : Bool}
  {p p' : Spot} {m m' n k u : Nat} {r r' : StepOut Loc} {e f q y : E} {x : Ev Loc} {w : Word} {z : Seat}

/-- A tale in which every thread has made all the calls of its tape. -/
structure Done (T : Tale v (fun t => (runs t).length) wins) : Prop extends Whole T where
  full : ∀ t, (runs t).length = (tape t (wins t)).length

/-- **A complete execution has such a tale.** -/
theorem done_tale (h : Host ℓ) (hr : (ℓ.prog program).Runs runs) (comp : (ℓ.prog program).Complete runs) (hx : (ℓ.prog program).Executes runs G)
    (ad : G.Admitted) : ∃ (v : View ℓ runs G) (wins : Thread ℓ → Bool) (T : Tale v (fun t => (runs t).length) wins), Done T := by
  have trace (t : Thread ℓ) : Prog.Later ((ℓ.prog program).env t) ((ℓ.prog program).env t).start (runs t) ∧
      ∃ x : Trace ((ℓ.prog program).env t) (runs t), x.st 0 = ((ℓ.prog program).env t).start ∧ Exited ((ℓ.prog program).env t) (x.st (runs t).length) := by
    obtain ⟨s,run,fate⟩ := comp t
    obtain ⟨x,start,last⟩ := trace_of_run (Project.Defined.issuedRun run)
    refine ⟨⟨s,Project.Defined.issuedRun run⟩,x,start,last ▸ fate.resolve_right fun ⟨t',i,r,j,issue,_⟩ => ?_⟩
    exact Prog.noCancel_of (fun _ _ _ _ _ mem => (no_line mem).2 _ _ _ rfl) hr.1 t' i j r issue
  choose later w start gone using trace
  obtain ⟨v,all,rfl,wins,won,pk⟩ := View.of h hx ad hr.2.1 later w start
  have R := Reach.full v h hx all
  have T := R.tale reckoned h won pk (handle_zero R (Kept.full all) reckoned h won (steps_all reckoned h) (fetches_all v reckoned h))
  refine ⟨v,wins,T,⟨all,matched T⟩,fun t => le_antisymm T.inside ?_⟩
  by_contra! lt
  obtain ⟨r,z,valid⟩ := T.ready le_rfl (List.getElem?_eq_getElem lt)
  obtain ⟨_,_,_,site,_⟩ := stepFacts valid
  exact absurd ((gone t).symm.trans site) nofun

theorem Done.did (D : Done T) (made : Made t (wins t) p) : ∃ m r, Did T t p m r := by
  obtain ⟨c,hc,op,rfl⟩ := made
  exact all_done T (D.full t) hc op

/-! ## The exit -/

/-- The exit's line is the last of a tail. -/
noncomputable def Role.leaves (r : Role) : Bool := (r.legs.tail.calls).all (decide <| · ≤ 883)

theorem Role.Ok.leaves {r : Role} (ok : r.Ok) : r.leaves = true := by by_roles ok

/-- **Every thread's last call is its exit.** -/
theorem exit_last (t : Thread ℓ) (win : Bool) : Made t win (farewell t 883) ∧ ∀ p, Made t win p → p.pc ≠ 883 → p < farewell t 883 := by
  refine ⟨(made_iff (by decide : 883 ∈ control)).mpr (.inr (.inr ⟨rfl,rfl⟩)),fun p made ne => ?_⟩
  rcases made_legs.mp made with ⟨e,_⟩ | ⟨i,_,⟨e,_⟩ | ⟨k,_,e,_⟩ | ⟨e,_⟩⟩ | ⟨e,line⟩
  on_goal 5 => have := of_decide_eq_true (List.all_eq_true.mp (Host.kind_role t win).leaves _ line)
  all_goals rw [e]; earlier

theorem Done.exits (D : Done T) (a : Did T t p m r) (ne : p.pc ≠ 883) (hq : G.ev q = .own t (t,m) k x) :
    ∃ e n, G.ev e = .own t (t,n) 0 .exit ∧ G.ctaOf e = t.1.val ∧ G.po q e := by
  obtain ⟨n,r',b⟩ := D.did (exit_last t (wins t)).1
  have run := b.took
  change Took _ _ .exit _ _ at run
  obtain ⟨rfl,_⟩ := Shape.exit run
  obtain ⟨e,_,he⟩ := b.own D.toWhole (k := 0) (j := 0) rfl
  exact ⟨e,n,he,own_cta v he,a.after b ((exit_last t (wins t)).2 _ a.made ne) hq he⟩

/-- `y` comes before a wait of CTA `u`. -/
def Seen (T : Tale v (fun t => (runs t).length) wins) (u : Nat) (y : E) : Prop :=
  ∃ t p m r q k x, Did T t p m r ∧ p.pc ≠ 883 ∧ t.1.val = u ∧ G.ev q = .own t (t,m) k x ∧ G.blocks q ∧ G.Before y q

theorem Seen.of (h : Seen T u f) (before : G.Before y f) : Seen T u y := by
  obtain ⟨t,p,m,r,q,k,x,a,ne,home,hq,blocks,after⟩ := h
  exact ⟨t,p,m,r,q,k,x,a,ne,home,hq,blocks,before.trans after⟩

theorem Done.outlived (D : Done T) (h : Seen T u y) : ∃ e, G.IsExit e ∧ G.ctaOf e = u ∧ G.BaseOrBefore y e := by
  obtain ⟨t,p,m,r,q,k,x,a,ne,home,hq,blocks,before⟩ := h
  obtain ⟨e,n,he,cta,po⟩ := D.exits a ne hq
  refine ⟨e,⟨_,_,_,he⟩,cta.trans home,.inr (before.tail (.inl (.inl ⟨.inl blocks,po,.inr ⟨.inr (.inr (.inr ⟨_,_,_,he⟩)),.inr (.inl fun no => ?_)⟩⟩)))⟩
  exact absurd no.1 (by simp [Exec.Writes,Exec.acc?,he])

/-! ## The start -/

/-- What a wait observed on a word of the machine came before it. -/
theorem observed (W : Whole T) {l : Loc} (is : counts l) (obs : G.Obs y q) (fp : G.fp q = [l]) (blocks : G.blocks q) : G.Before y q := by
  have step {a b : E} (rf : ∃ l, G.rf a l b) (at_ : G.fp b = [l]) : G.In a l ∧ G.Writes a := by
    obtain ⟨l',rf⟩ := rf
    obtain ⟨wa,_,ia,ib⟩ := v.admitted.wf.rf_wf _ _ _ rf
    rw [Exec.In,at_,List.mem_singleton] at ib
    exact ⟨ib ▸ ia,wa⟩
  have chain {R : E → E → Prop} (sub : ∀ {a b}, R a b → ∃ l, G.rf a l b) (h : Relation.TransGen R y q) : G.Before y q := by
    have : ∀ {b}, Relation.TransGen R y b → G.fp b = [l] → G.obj b ∨ G.blocks b → G.Before y b := by
      intro b h
      induction h with
      | single e => exact fun _ way => .single (.inr (.inr (sub e)))
      | tail before e ih =>
        intro at_ way
        obtain ⟨ia,wa⟩ := step (sub e) at_
        have real : ¬G.IsInit _ := Exec.Reads.not_init (by
          rcases before with ⟨e'⟩ | ⟨_,e'⟩ <;> (obtain ⟨_,rf⟩ := sub e'; exact (v.admitted.wf.rf_wf _ _ _ rf).2.1))
        obtain ⟨obj,fp⟩ := word_step W is (.inr wa) real ia
        exact (ih fp (.inl obj)).tail (.inr (.inr (sub e)))
    exact this h fp (.inr blocks)
  rcases obs with h | ⟨h,_⟩
  · exact chain (fun e => e.1) h
  · exact chain (fun e => e.1) h

/-- **What a thread does or issues past the cluster barrier comes after an event of each CTA of its pair.** -/
theorem Did.started (W : Whole T) (a : Did T t p m r) (late : heading 156 < p) (hf : G.ev f = .own t (t,m) k x) (kind : y = f ∨ G.issueOf y = some f)
    (near : pair s = pair t) : ∃ o, G.IsThread o ∧ G.ctaOf o = s.1.val ∧ G.Before o y := by
  obtain ⟨j,rj,ltj,J⟩ := a.before (Fp4.gated t (wins t)).2.2 late
  obtain ⟨_,rec⟩ := J.round (List.getElem?_eq_some_iff.mp J.row).1.le
  obtain ⟨q,_,hq⟩ := J.own W (k := 2) (j := 0) (by rw [rec]; rfl)
  obtain ⟨o,_,_,i,_,_,ho,obs⟩ := round_seen T near hq
  have blocks : G.blocks q := by rw [Exec.blocks,Exec.acc?,hq]; rfl
  have go : G.Before o f := (observed W (l := ((ℓ.prog program).env t).round 2) rfl obs (by rw [Exec.fp,hq]; rfl) blocks).tail
    (.inl (.inl ⟨.inl blocks,v.index.part.events.order hq hf (.inl ltj),.inl (by rw [Exec.acq,Exec.acc?,hq]; rfl)⟩))
  refine ⟨o,⟨_,_,_,_,ho⟩,own_cta v ho,?_⟩
  rcases kind with rfl | issued
  · exact go
  · exact go.tail (.inl (.inr (.inl issued)))

/-! ## Every payment is waited for -/

/-- Lane `l` of CTA `u`. -/
theorem lane (h : Host ℓ) (hu : u < 2 * crowd ℓ) {l : Nat} (hl : l < 192) : ∃ t : Thread ℓ, t.1.val = u ∧ t.2.val = l :=
  ⟨(⟨u,by rw [h.ctas]; exact hu⟩,⟨l,by rw [h.threads]; exact hl⟩),rfl,rfl⟩

/-- **A payment is waited for in the word's own CTA.** -/
theorem Pays.awaited (h : Host ℓ) (real : w.Real ℓ) (due : z ∈ due w) {ref : Ref} (pay : Pays ℓ w n z t p ref) (made : Made t win p) :
    ∃ t' p' n', Asks ℓ w n' t' p' ∧ n < n' ∧ ∀ win, Made t' win p' := by
  have pos := steps_pos h
  have warp {t : Thread ℓ} {l : Nat} (e : t.2.val = l) : kind t = if l / 32 = 4 ∨ l / 32 = 5 then l / 32 else if l / 32 = 0 then 0 else 1 := by
    unfold kind; rw [e]
  cases w with
  | full a g =>
    obtain ⟨lt,_⟩ := loader_waits h due pay made
    obtain ⟨t',cta,l⟩ := lane h (u := 2*a) (by have := real.1; omega) (l := 128) (by decide)
    have k4 : kind t' = 4 := warp l
    have pa : Fp4.pair t' = a := by unfold Fp4.pair; omega
    have r0 : rank t' = 0 := by unfold rank; omega
    exact ⟨t',_,n+1,⟨k4,r0,pa,n,rfl,rfl⟩,Nat.lt_succ_self n,fun win => (calls_step h (by omega) (by decide)).mpr ⟨by rw [pa]; exact lt,by simp [Role.inStep,role,k4,r0]⟩⟩
  | empty u g =>
    obtain ⟨lt,_⟩ := mma_waits h pay made
    have g5 : g < 5 := real.2
    obtain ⟨t',cta,l⟩ := lane h real.1 (l := 160) (by decide)
    have k5 : kind t' = 5 := warp l
    have pa : Fp4.pair t' = u/2 := by unfold Fp4.pair; omega
    by_cases next : 5*(n+1)+g < turns ℓ (u/2) * steps ℓ
    · exact ⟨t',_,n+1,⟨k5,cta,.inl ⟨by rw [pa]; exact next,rfl⟩⟩,Nat.lt_succ_self n,fun win =>
        (calls_step h (by omega) (by decide)).mpr ⟨by rw [pa]; exact next,by simp [Role.inStep,role,k5]⟩⟩
    · obtain ⟨j,hj,e⟩ : ∃ j < 5, 5*(n+1)+g = turns ℓ (u/2) * steps ℓ + j := ⟨5*(n+1)+g - turns ℓ (u/2) * steps ℓ,by omega,by omega⟩
      refine ⟨t',_,n+1,⟨k5,cta,.inr ⟨j,hj,by rw [pa]; exact e,rfl⟩⟩,Nat.lt_succ_self n,fun win => ?_⟩
      have line : ∀ j < 5, 338 + 9*j ∈ control ∧ drains.contains (338 + 9*j) = true := by decide
      exact (made_iff (line j hj).1).mpr (.inr (.inr ⟨rfl,by
        change (role t' win).inTail (338 + 9*j) = true
        simp [Role.inTail,role,k5,List.contains_iff_mem.mp (line j hj).2]⟩))
  | accFull u =>
    obtain ⟨lt,_⟩ := filler_waits pay made
    obtain ⟨t',cta,l⟩ := lane h (show u < 2 * crowd ℓ from real) (l := 0) (by decide)
    have k0 : kind t' = 0 := warp l
    have pa : Fp4.pair t' = u/2 := by unfold Fp4.pair; omega
    exact ⟨t',_,n+1,⟨by omega,cta,n,rfl,rfl⟩,Nat.lt_succ_self n,fun win => (calls_opening (by decide)).mpr ⟨by rw [pa]; exact lt,by simp [Role.inOpening,role,k0]⟩⟩
  | accEmpty a =>
    obtain ⟨lt,_⟩ := epilogue_waits due pay made
    obtain ⟨t',cta,l⟩ := lane h (u := 2*a) (by have : a < crowd ℓ := real; omega) (l := 128) (by decide)
    have k4 : kind t' = 4 := warp l
    have pa : Fp4.pair t' = a := by unfold Fp4.pair; omega
    have r0 : rank t' = 0 := by unfold rank; omega
    by_cases next : n+1 < turns ℓ a
    · exact ⟨t',_,n+1,⟨k4,r0,pa,.inl ⟨next,rfl⟩⟩,Nat.lt_succ_self n,fun win => (calls_opening (by decide)).mpr ⟨by rw [pa]; exact next,by simp [Role.inOpening,role,k4,r0]⟩⟩
    · exact ⟨t',_,n+1,⟨k4,r0,pa,.inr ⟨by omega,rfl⟩⟩,Nat.lt_succ_self n,fun win => (made_iff (by decide : 637 ∈ control)).mpr (.inr (.inr ⟨rfl,by
        change (role t' win).inTail 637 = true
        simp [Role.inTail,role,k4,r0]⟩))⟩
  | paired u =>
    obtain ⟨n0,_⟩ := id pay
    obtain ⟨t',cta,l⟩ := lane h (show u < 2 * crowd ℓ from real) (l := 0) (by decide)
    have k0 : kind t' = 0 := warp l
    exact ⟨t',_,1,⟨k0,cta,rfl,rfl⟩,by omega,fun win => (made_iff (by decide : 879 ∈ control)).mpr (.inr (.inr ⟨rfl,by
      change (role t' win).inTail 879 = true
      simp [Role.inTail,role,k0]⟩))⟩

/-- The event of a wait that asks for laps of a word. -/
theorem Did.asks (W : Whole T) (a : Did T t p m r) (real : w.Real ℓ) (asks : Asks ℓ w n t p) :
    ∃ q x, v.name q = .own t m 1 0 ∧ G.ev q = .own t (t,m) 1 x ∧ G.blocks q := by
  obtain ⟨⟨o,sc,d,b,call,_⟩,_⟩ := Fp4.asked (x := data ((v.run t).st m)) real asks
  have bd := Word.bounds real
  have run := a.took
  rw [call] at run
  obtain ⟨_,_,rfl,_⟩ := Shape.wait (T.host.mbar .own (by omega) bd.1) run
  obtain ⟨q,name,ev⟩ := a.own W (k := 1) (j := 0) rfl
  exact ⟨q,_,name,ev,by rw [Exec.blocks,Exec.acc?,ev]; rfl⟩

/-- **Every payment is made, and comes before a wait of the word's CTA.** -/
theorem Done.paid (D : Done T) (real : w.Real ℓ) (due : z ∈ due w) {ref : Ref} (pay : Pays ℓ w n z t p ref) (made : Made t (wins t) p) :
    ∃ m r e, Did T t p m r ∧ v.name e = ref.name t m ∧ Seen T w.home e := by
  obtain ⟨t',p',n',asks,lt,made'⟩ := pay.awaited T.host real due made
  obtain ⟨m',r',a⟩ := D.did (made' (wins t'))
  obtain ⟨q,x,name,ev,blocks⟩ := a.asks D.toWhole real asks
  obtain ⟨⟨_,_,_,_,call,_⟩,home,_⟩ := Fp4.asked (x := fun _ => 0) real asks
  obtain ⟨m,r,e,b,ne,path⟩ := carried_by D.toWhole real asks a name lt due pay fun one => by
    obtain ⟨c,hc,op,rfl⟩ := made; exact elected hc op one
  exact ⟨m,r,e,b,ne,t',p',m',r',q,1,x,a,(fun no => by rw [callAt,no] at call; cases call),home.symm,ev,blocks,path.before⟩

end Lachesis.Fp4
