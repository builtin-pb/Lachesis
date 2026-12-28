import Kernels.GemmFp4.RingEvents
import Kernels.GemmFp4.RingOrders

/-! # The order from a load to matrix work -/
namespace Lachesis.GemmFp4
open Front Static Warp Exec Stall
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000
variable {ℓ : KLaunch} {E : Type} {X : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {runs : Thread ℓ → List (StepOut Loc)} {e f g w : E}
  {u k n m : Nat} {t : Thread ℓ} {c : Slot} {name : E → Name (Thread ℓ) Loc}
  (a : ℓ.Admits text.program) (h : Contract ℓ text.program) (hr : (ℓ.prog text.program).Runs runs)
  (hx : (ℓ.prog text.program).Executes runs X) (ad : X.Admitted)
  (named : ∀ e, (ℓ.prog text.program).evAt runs (name e) = some ((X.ev e).mapE name))
  (inj : Function.Injective name)

  {p p' : Spot} {N j q : Nat} {r r' : StepOut Loc}
  {t' : Thread ℓ} {N' q' m' o : Nat} {x y i i' s : E} {op : AsyncOp}
  (cover : ∀ v, ((ℓ.prog text.program).evAt runs v).isSome → ∃ e, name e = v)

include hx in
theorem signal_cta {a : Nat} {up : Upd} {z : Val} (own : X.ev i = .own t (t,m) k (.issue op)) (ev : X.ev e = .unit i (.signal (bytes u a 8) up z)) :
    X.ctaOf e = u := by
  have := octet_home hx u a
  simp only [Exec.ctaOf,Exec.thOf,ev,own,Access.signal,bytes,Dynamic.bytes,List.range_succ_eq_map,List.map_cons,List.find?_cons,Nat.add_zero,this.1,decide_true,Option.map_some,this.2,Option.getD_some]

/-! ## The three orders -/

theorem Fill.done (F : Fill X runs name t N q m x i s) : X.CompletedBy x s := by
  obtain ⟨tx,z,ev⟩ := F.signal
  exact ⟨F.access.mem,.inl ⟨⟨i,F.unit,by rw [issueOf,ev]⟩,by simp [Exec.obj,acc?,ev,Access.signal]; rfl⟩⟩


theorem Did.won (d : Did runs t p m r) (line : p.pc ∈ single) : wins ℓ t := by
  obtain ⟨c,hc,op,rfl⟩ := d.slot
  exact chose (List.mem_of_getElem? hc) op line

include h hx in
/-- The event by which a wait returns. -/
theorem Did.hears {b : Word} (D : Did runs t p m r) (real : b.Real ℓ) (ask : Asks ℓ b k t p) :
    ∃ w o sc v, (ledger (fun t => (runs t).length) X name).wait b k w ∧
      X.ev w = .own t (t,m) 1 (.acc ⟨b.fp,.read (.strong o sc) (.wait (.parity (k % 2 == 0))) v⟩) ∧ (p.pc ∈ heeds → o = .acquire) ∧ (p.pc = 608 ∨ sc = .cluster) := by
  obtain ⟨_,_,run⟩ := D.took
  obtain ⟨o,sc,x,y,shape,how⟩ := ask.record h real run
  obtain ⟨w,ev⟩ := hx.own_event (t:=t) (i:=m) (k:=1) (j:=0) (x := .acc ⟨b.fp,.read (.strong o sc) (.wait (.parity (k % 2 == 0))) y⟩)
    (by rw [ownAt,D.row,Option.bind_some,shape];rfl)
  exact ⟨w,o,sc,y,D.wait real ask ev,ev,how⟩

include a h hr hx ad named inj
theorem handed {b : Word} {z : Seat}
    (wait : (ledger (fun t => (runs t).length) X name).wait b n w)
    (lt : k < n) (due : z ∈ due b) :
    ∃ t p ref m r e, Pays ℓ b k z t p ref ∧ Did runs t p m r ∧ name e = ref.name t m ∧
      (X.MorallyStrong e w → X.Obs e w) := by
  have full := Window.full hx
  have rules := full.rules a h hr ad named inj (fun _ => le_rfl)
  obtain ⟨e,ar,_,path⟩ := ((rules.good ad w).wait wait).reached k lt _ (Word.position_lt due)
  obtain ⟨_,z',due',pos,t,m,c,ref,le,slot,op,pay,key⟩ := ar
  obtain rfl := Word.position_inj due' due pos
  obtain ⟨r,row⟩ := ref_row named key
  exact ⟨_,_,_,_,_,_,pay,⟨row,⟨_,slot,op,rfl⟩,full.called a h hr ad le row slot op⟩,key,path⟩

/-- A load comes before every wait of its CTA for a later lap of the stage. -/
theorem Fill.heard (F : Fill X runs name t N q m x i s) (w5 : kind t = 5) {sc : Scope} {odd : Bool} {v : Val}
    (wait : (ledger (fun t => (runs t).length) X name).wait (.full t.1.val (N % 5)) k w) (less : N / 5 < k)
    (ev : X.ev w = .own t' (t',n) 1 (.acc ⟨(Word.full t.1.val (N%5)).fp,.read (.strong .acquire sc) (.wait (.parity odd)) v⟩))
    (cta : t'.1.val = t.1.val) : X.BasePath s w := by
  have here : ∀ q ∈ ships, (q ≠ 232 ∧ q ≠ 616) ∧ ∀ r < 2, (r,q) ∈ GemmFp4.due (.full r 0) := by decide
  obtain ⟨⟨no,no'⟩,due⟩ := here q F.ship
  obtain ⟨_,d⟩ := F.did
  have pay : Pays ℓ (.full t.1.val (N%5)) (N/5) (rank t,q) t (inStep ℓ N q) (.unit 0 2) :=
    ⟨by rw [ite_eq_right no']; exact w5,rfl,rfl,by rw [Nat.div_add_mod],(ite_eq_right (by simp [no,no'])).symm⟩
  have path := (saw a h hr hx ad named inj (d.arr wait.1 (by rw [due_rank]; exact due _ (rank_lt t)) pay F.signalName) wait less).2
  obtain ⟨tx,z,sig⟩ := F.signal
  exact signal_heard sig ev (by rw [signal_cta hx F.issue sig,hx.own_cta ev]; exact cta.symm) path

/-- **What a matrix unit waited for.** Before a unit reads a stage in CTA `u`, that CTA's MMA warp has waited for the stage, and what a load
did there before that wait returned comes before the unit's read: in the first CTA the warp that issues the unit waited itself, in the second
the relay did, which then crossed its fence and told the first. -/
theorem Used.heard {u : Nat} (U : Used X runs t N q m u o y i) (lead : Lead t (wins ℓ t)) (lt : N < turns ℓ (pair t) * steps ℓ) :
    ∃ t' n w sc v, (ledger (fun t => (runs t).length) X name).wait (.full u (N % 5)) (N / 5 + 1) w ∧
      X.ev w = .own t' (t',n) 1 (.acc ⟨(Word.full u (N%5)).fp,.read (.strong .acquire sc) (.wait (.parity ((N/5+1) % 2 == 0))) v⟩) ∧ t'.1.val = u ∧
      ∀ {x s}, X.Writes x → (∀ l, X.In x l → ∃ j, l = octet u j) → X.CompletedBy x s → X.BasePath s w → X.BaseCause x y := by
  obtain ⟨w4,r0,_⟩ := lead
  obtain ⟨_,D⟩ := U.did
  have late : 458 < q := (by decide : ∀ q ∈ feeds, 458 < q) q U.feed
  have own := own_eq t; have big := h.pair_lt t; have five := Nat.div_add_mod N 5
  have made {g : Nat} (line : g ∈ [457,458]) : Made t (wins ℓ t) (inStep ℓ N g) :=
    (calls_step h (by omega) ((by decide : ∀ q ∈ [457,458], q ∈ control) g line)).mpr
      ⟨lt,by simp only [List.mem_cons,List.not_mem_nil,or_false] at line; rcases line with rfl|rfl <;> simp [Role.inStep,role,w4,r0]⟩
  obtain ⟨n,_,_,Dw⟩ := D.prior a h hr hx ad (made (g := 457) (by decide)) (step_lt (.inr ⟨rfl,by omega⟩))
  obtain ⟨_,_,fm,Df⟩ := D.prior a h hr hx ad (made (g := 458) (by decide)) (step_lt (.inr ⟨rfl,late⟩))
  obtain ⟨w,_,_,v,wait,ev,acq,clu⟩ := Dw.hears h hx (name := name) (b := .full t.1.val (N%5)) (k := N/5+1) ⟨by omega,by omega⟩
    ⟨rfl,.inr ⟨w4,N/5,rfl,by rw [ite_eq_left r0,five]⟩⟩
  obtain rfl := acq (by decide : 457 ∈ heeds)
  obtain rfl := clu.resolve_left (by decide : ¬457 = 608)
  obtain ⟨f,hf⟩ := Df.fence hx (fun _ => rfl)
  obtain ⟨op,com,issue⟩ := U.issue
  have after : X.BasePath w i := path_after hf (hx.upTo.order ev hf (.inl (Dw.lt Df (step_lt (.inr ⟨rfl,by decide⟩)))))
    (hx.upTo.order hf issue (.inl fm)) (by rw [Exec.tcgen05,issue]; cases op <;> first | rfl | cases com) (Exec.allocator_read ev)
  have unit : X.IssueEdge i y := ⟨U.access.mem,U.unit⟩
  rcases (show u = t.1.val ∨ u = t.1.val + 1 by have := U.near; omega) with rfl | rfl
  · exact ⟨t,n,w,_,v,wait,ev,rfl,fun _ _ done path => done.reach.path (path.trans (after.trans unit.base))⟩
  have even : t.1.val % 2 = 0 := by omega
  obtain ⟨t',p',ref,m',r',e,pay,D',ne,path⟩ := handed a h hr hx ad named inj (z := (1,616)) (k := N/5) wait (Nat.lt_succ_self _) (by simp [due,even])
  obtain ⟨_,ask,made',before⟩ := relay_waits h even pay D'.made
  obtain ⟨w4',same,r1,rfl,rfl⟩ := pay
  replace w4' : kind t' = 4 := w4'
  replace r1 : rank t' = 1 := r1
  rw [five] at ask made' before D'
  have own' := own_eq t'
  obtain ⟨n',_,_,Dw'⟩ := D'.prior a h hr hx ad made' before
  have won' := D'.won (show 616 ∈ single by decide)
  have fence : Made t' (wins ℓ t') (inStep ℓ N 612) := (calls_step h (by omega) (by decide)).mpr
    ⟨by rw [same]; exact lt,by simp [Role.inStep,role,w4',r1,won']⟩
  obtain ⟨_,_,fm',Df'⟩ := D'.prior a h hr hx ad fence (step_lt (.inr ⟨rfl,by decide⟩))
  obtain ⟨w',_,sc,v',wait',ev',acq',_⟩ := Dw'.hears h hx (name := name) (b := .full (t.1.val+1) (N%5)) (k := N/5+1) ⟨by omega,by omega⟩ ask
  obtain rfl := acq' (by decide : 608 ∈ heeds)
  obtain ⟨f',hf'⟩ := Df'.fence hx (c := .restricted (.sharedCta false)) (fun _ => rfl)
  obtain ⟨_,_,run⟩ := D'.took
  change Flow.Took _ _ (.arrive (.strong (.relaxed,.relaxed) .cluster) .cluster 575
    (.imm (place (1 - rank t') (full' ((N / steps ℓ * steps ℓ + N % steps ℓ) % 5)))) (.imm 1) (.imm 0)) _ _ at run
  rw [Nat.div_add_mod',r1] at run
  obtain ⟨_,rfl⟩ := arrival_record (h.mbar (t := t') (.pair 0 (by decide)) (by unfold full'; omega) (by unfold full'; omega)) (by decide) run
  rw [show 2 * pair t' + 0 = t.1.val by omega] at D'
  have post := Prog.ev_own named (show name e = .own t' m' 0 0 from ne) (by rw [ownAt,D'.row]; rfl)
  have clu {g k l} {b : Ev Loc} (hg : X.ev g = .own t' (t',k) l b) : X.cluOf g = X.cluOf w := by
    obtain ⟨_,_,_,_,_,_,clu,_⟩ := hx.upTo
    rw [cluOf,cluOf,hx.own_cta hg,hx.own_cta ev,clu]
    exact h.clu_same (show pair t' = pair t by omega)
  have sync := arrive_passed post ev (clu post) path hf' (by rw [Exec.rel,hf']; rfl) (hx.upTo.order hf' post (.inl fm'))
    (by rw [ScopeIncludes,scope?,hf']; exact clu hf') (by rw [ScopeIncludes,scope?,acc?,ev]; exact (clu hf').symm)
  refine ⟨t',n',w',sc,v',wait',ev',by omega,fun wr span done path' => relay done (path'.trans (path_plain
    (hx.upTo.order ev' hf' (.inl (Dw'.lt Df' (step_lt (.inr ⟨rfl,by decide⟩))))) (.inl (by rw [Exec.tcgen05,ev'])) (by rw [Exec.tcgen05,hf'])))
      sync ev (fun _ => ?_) after unit⟩
  rw [Restricts,hf']
  refine ⟨.inr wr,fun l hl => ?_⟩
  obtain ⟨_,rfl⟩ := span l hl
  rw [(octet_home hx _ _).1,(octet_home hx _ _).2,hx.own_cta hf']
  exact ⟨rfl,show t.1.val + 1 = t'.1.val by omega⟩

/-- **A fill comes before the matrix reads of its own and later laps.** -/
theorem Fill.used (F : Fill X runs name t N q m x i s) (w5 : kind t = 5)
    (U : Used X runs t' N' q' m' u o y i') (lead : Lead t' (wins ℓ t'))
    (lt : N' < turns ℓ (pair t') * steps ℓ) (at_ : t.1.val = u) (stage : N % 5 = N' % 5)
    (le : N ≤ N') : X.Cause x y := by
  subst at_
  obtain ⟨_,_,w,_,_,wait,ev,cta,go⟩ := U.heard a h hr hx ad named inj lead lt
  rw [← stage] at wait ev
  exact .inl ((go F.writes.1 (fun l hl => have ⟨_,_,e⟩ := F.span l hl; ⟨_,e⟩) F.done (F.heard a h hr hx ad named inj w5 wait (by omega) ev cta)).one_proxy
    (fun e => U.reads (e ▸ F.writes.1)) (F.access.proxy.trans U.access.proxy.symm) (.inr (F.access.home.trans U.access.home.symm)))

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.Fill.used
