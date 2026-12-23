import Proofs.Snapshot.Fp4Gemm.StallSeats
import Proofs.Snapshot.Fp4Gemm.StallMeet
import Proofs.Snapshot.Fp4Gemm.HandleStops
import Proofs.Snapshot.Fp4Gemm.Handoff
import Proofs.Snapshot.Fp8Gemm.Named.Ledger

/-! # The CTA's barriers as a trace

Use `n` of a barrier closes once each of its seats has arrived for the `n`-th time (`rota`), and only the uses write its word
(`uses_only`). So the counting argument of the mbarriers holds for it (`bars_project`), in an execution and in a stall. -/
namespace Lachesis.Fp4
open Front Static Project Warp Protocol
open Flow (Term Valuation State Took)

variable {ℓ : KLaunch} {E : Type} {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {v : View ℓ runs G} {live : Thread ℓ → Nat} {wins : Thread ℓ → Bool} {T : Tale v live wins} {t s : Thread ℓ}
  {m n u k : Nat} {r : StepOut Loc} {c : Slot} {e : E} {one : Bool}

open Classical in
/-- The threads that sit at a barrier of CTA `u`. -/
noncomputable def sitting (ℓ : KLaunch) (one : Bool) (u : Nat) : Finset (Thread ℓ) := Finset.univ.filter fun t => t.1.val = u ∧ Sits one t

theorem mem_sitting : t ∈ sitting ℓ one u ↔ t.1.val = u ∧ Sits one t := by simp [sitting]

theorem sitting_card (h : Host ℓ) (hu : u < ℓ.nctas) : (sitting ℓ one u).card = quota one := by
  classical
  have all : ∀ m, m = 192 → ((Finset.univ : Finset (Fin m)).filter fun t : Fin m => if one then t.val / 32 < 4 else t.val / 32 ≠ 5).card = quota one := by
    rintro _ rfl; cases one <;> decide +kernel
  refine Eq.trans (congrArg _ (Finset.ext fun t => ?_))
    ((Finset.card_map ⟨((⟨u,hu⟩ : Fin ℓ.nctas),·),fun _ _ e => (Prod.mk.inj e).2⟩).trans (all _ h.threads))
  simp only [mem_sitting,Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and]
  have small : t.2.val / 32 < 6 := by have := t.2.isLt; have := h.threads; omega
  have who : Sits one t ↔ if one then t.2.val / 32 < 4 else t.2.val / 32 ≠ 5 := by
    cases one <;> simp only [Sits,Bool.false_eq_true,ite_true,ite_false] <;> unfold kind <;> split_ifs <;> omega
  rw [who]
  constructor
  · rintro ⟨rfl,b⟩; exact ⟨t.2,b,rfl⟩
  · rintro ⟨x,b,rfl⟩; exact ⟨rfl,b⟩

/-- The program's lines at a barrier. -/
theorem bar_forms {q : Nat} {g : Guard Nat} {a n : Src Nat} {f : BarForm Nat} (site : program.body[q]? = some (g,.bar a n f)) :
    f = .sync ∧ ∃ one, a = .imm (barId one).val ∧ n = .imm (quota one) ∧ q ∈ if one then [819,834,873] else [378,644] := by
  have all : (program.body.zipIdx.all fun (l,q) => match l.2 with
      | .bar a n f => [true,false].any fun one => decide (f = .sync ∧ a = .imm (barId one).val ∧ n = .imm (quota one) ∧ q ∈ if one then [819,834,873] else [378,644])
      | _ => true) = true := by by_computation
  obtain ⟨one,_,h⟩ := List.any_eq_true.mp (List.all_eq_true.mp all ((g,.bar a n f),q) (List.mk_mem_zipIdx_iff_getElem?.2 site))
  have h := of_decide_eq_true h
  exact ⟨h.1,one,h.2⟩

theorem weight_one (h : Host ℓ) : weight ((ℓ.prog program).env t) = 1 := by unfold weight; rw [Warp.peers (by rw [h.threads])]; split <;> rfl

/-- The record of a use of a barrier: the warp's meeting, the arrival and the wait. -/
theorem Did.use (a : Did T t (visit one t n) m r) (sits : Sits one t) : ∃ mt x w,
    r = ⟨syncEvs ((ℓ.prog program).env t) ((v.run t).st m) (barId one).val false mt ++
      [[Named.arrival (.bar t.1.val (barId one)) (quota one) x],[Named.pass (.bar t.1.val (barId one)) x.phase w]],[]⟩ := by
  have run := a.took
  rw [visit_call one n _ sits] at run
  have size : ((ℓ.prog program).env t).barCount (quota one % 2^32) true = some (quota one) := by cases one <;> rfl
  obtain ⟨mt,x,w,shape,_⟩ := Shape.barrier a.clean (id := barId one) (by cases one <;> rfl) size run
  have q : quota one % 2^32 = quota one := by cases one <;> rfl
  exact ⟨mt,x,w,by rw [shape,weight_one T.host,q]; rfl⟩

/-- A record that shows an event past its first stage did not fail. -/
theorem Tale.fine (T : Tale v live wins) (le : m ≤ live t) (hc : (tape t (wins t))[m]? = some c) (op : c.op.isSome)
    (more : ∀ x, waitsMore (callAt t c.spot x)) (name : v.name e = .own t m (k+1) 0) : ∃ r, Did T t c.spot m r := by
  have row := List.getElem?_eq_getElem (v.index.record (e := e) (t := t) (i := m) (by rw [name]; rfl))
  have took := T.took le row hc op
  rcases heads_or (more _) took (T.at_ le hc).2.1 with ⟨ok,_⟩ | ⟨_,_,_,bad⟩
  · exact ⟨_,row,⟨c,hc,op,rfl⟩,took,ok⟩
  have read := v.index.atName e
  rw [name] at read
  simp [Prog.evAt,ownAt,row,bad] at read

/-- The arrival and the wait of a use, by either's event. -/
theorem Happens.use (T : Tale v live wins) (sits : Sits one t) (h : Happens v live wins t (visit one t n) (.own (k+1) 0) e) :
    ∃ m r x w, m ≤ live t ∧ Did T t (visit one t n) m r ∧ v.name e = .own t m (k+1) 0 ∧ r.unit = [] ∧
      r.own[2]? = some [Named.arrival (.bar t.1.val (barId one)) (quota one) x] ∧ r.own[3]? = some [Named.pass (.bar t.1.val (barId one)) x.phase w] := by
  obtain ⟨m,c,le,hc,op,at_,name⟩ := h
  obtain ⟨r,did⟩ := T.fine le hc op (fun x => by rw [at_,visit_call one n x sits]; rfl) name
  rw [at_] at did
  obtain ⟨mt,x,w,rfl⟩ := did.use sits
  exact ⟨m,_,x,w,le,did,name,rfl,rfl,rfl⟩

/-- **Whoever touches a barrier's word is at a use of it.** -/
theorem uses_only {w : Bool} (le : m ≤ live t) (row : (runs t)[m]? = some r) (hit : Touch r (.bar u (barId one)) w) :
    t.1.val = u ∧ Sits one t ∧ ∃ n < uses one t, Did T t (visit one t n) m r := by
  obtain ⟨c,hc,at_,valid⟩ := T.valid le row
  have op : c.op.isSome := by
    by_contra no
    rw [T.silent le row hc (by simpa using no)] at hit
    rcases hit with ⟨h,_⟩ | ⟨h,_⟩ <;> cases h
  obtain ⟨cta,g,a,n,f,_,_,_,_,_,site,which,_⟩ := Named.record (fun p g a n f s => .inl (bar_forms s).1) valid hit
  obtain ⟨-,one₀,rfl,-,line⟩ := bar_forms site
  obtain rfl : one₀ = one := by
    cases one₀ <;> cases one <;> first | rfl | exact absurd (Option.some.inj which) (by decide)
  rw [at_.1] at line
  obtain ⟨one',sits,n',lt,at'⟩ := (visit_iff (by revert line; cases one₀ <;> simp [barLines] <;> omega)).mp ⟨c,List.mem_of_getElem? hc,op,rfl⟩
  obtain rfl : one' = one₀ := by
    rw [at'] at line
    cases one' <;> cases one₀ <;> first | rfl | (exfalso; revert line; simp only [visit,Bool.false_eq_true,ite_false,ite_true]; split_ifs <;> simp [farewell]; done)
  have took := T.took le row hc op
  have ok := heads_touch (by rw [at',visit_call one' n' _ sits]; rfl) took at_.2.1 hit
  exact ⟨cta,sits,n',lt,row,⟨c,hc,op,at'⟩,at' ▸ took,ok⟩

/-- The uses of a barrier of CTA `u` as a trace: use `n` is paid by each seat's arrival. -/
noncomputable def rota (one : Bool) (u : Nat) (_ : Tale v live wins) : Protocol.Trace Unit (Thread ℓ) E where
  kind _ := .named fun _ => quota one
  batch _ _ := .uniform (sitting ℓ one u) 1
  mark _ n t e := n < uses one t ∧ Happens v live wins t (visit one t n) (.own 2 0) e
  Ask _ m e := ∃ t n, t ∈ sitting ℓ one u ∧ m = n+1 ∧ n < uses one t ∧ Happens v live wins t (visit one t n) (.own 3 0) e
  unique := by
    rintro _ n t a b ⟨_,m,c,_,hc,_,at_,name⟩ ⟨_,m',c',_,hc',_,at',name'⟩
    obtain rfl := (sorted_index (tape_sorted t (wins t)) hc hc').2.mp (at_.trans at'.symm)
    exact v.index.inj (name.trans name'.symm)

theorem seat_arrived (T : Tale v live wins) (sits : Sits one t) (h : Happens v live wins t (visit one t n) (.own 2 0) e) :
    ∃ m r a, m ≤ live t ∧ Did T t (visit one t n) m r ∧ v.name e = .own t m 2 0 ∧ G.ev e = .own t (t,m) 2 (Named.arrival (.bar t.1.val (barId one)) (quota one) a) := by
  obtain ⟨m,r,a,w,le,did,name,_,arr,_⟩ := h.use T sits
  exact ⟨m,r,a,le,did,name,v.index.own name did.row (by rw [arr]; rfl)⟩

theorem seat_waited (T : Tale v live wins) (sits : Sits one t) (h : Happens v live wins t (visit one t n) (.own 3 0) e) :
    ∃ m a w q, G.ev e = .own t (t,m) 3 (Named.pass (.bar t.1.val (barId one)) a.phase w) ∧
      G.ev q = .own t (t,m) 2 (Named.arrival (.bar t.1.val (barId one)) (quota one) a) ∧ Happens v live wins t (visit one t n) (.own 2 0) q ∧ G.po q e := by
  obtain ⟨m,r,a,w,le,did,name,_,arr,wait⟩ := h.use T sits
  have ev := v.index.own name did.row (v := Named.pass (.bar t.1.val (barId one)) a.phase w) (by rw [wait]; rfl)
  obtain ⟨q,hq⟩ := v.index.part.earlier ev (by rw [Exec.obj,Exec.acc?,ev]; rfl) (by rw [Exec.Reads,Exec.acc?,ev]; rfl)
    (i' := m) (k' := 2) (j' := 0) (y := Named.arrival (.bar t.1.val (barId one)) (quota one) a) (.inr ⟨rfl,by decide⟩)
    (by rw [ownAt,did.row,Option.bind_some,arr]; rfl)
  obtain ⟨c,hc,op,at_⟩ := did.slot
  exact ⟨m,a,w,q,ev,hq,⟨m,c,le,hc,op,at_,v.index.stage hq did.row (by simp [arr])⟩,v.index.part.events.order hq ev (.inr ⟨rfl,by decide⟩)⟩

/-- **The counting argument holds for the barriers.** -/
theorem bars_project (T : Tale v live wins) (hu : u < ℓ.nctas) : (rota one u T).Projects G := by
  have word {e} (h : (rota one u T).On () e) : G.obj e ∧ G.fp e = [.bar u (barId one)] := by
    rcases h with ⟨n,t,mem,_,h⟩ | ⟨_,t,n,mem,_,_,h⟩ <;> obtain ⟨rfl,sits⟩ := mem_sitting.mp mem
    · obtain ⟨_,_,_,_,_,_,ev⟩ := seat_arrived T sits h
      exact ⟨by rw [Exec.obj,Exec.acc?,ev]; rfl,by rw [Exec.fp,ev]; rfl⟩
    · obtain ⟨_,_,_,_,ev,_⟩ := seat_waited T sits h
      exact ⟨by rw [Exec.obj,Exec.acc?,ev]; rfl,by rw [Exec.fp,ev]; rfl⟩
  have total (n : Nat) : ((rota one u T).batch () n).arrivals (sitting ℓ one u) = quota one := by
    change ∑ _i ∈ sitting ℓ one u, 1 = _
    simpa using sitting_card (one := one) T.host hu
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · apply v.index.part.events.finite_noninitial.subset
    rintro e ⟨w,action⟩ ⟨l,a,init⟩
    have := (word (e := e) action).1
    simp [Exec.obj,Exec.acc?,init] at this
  · rintro ⟨⟩ _
    obtain ⟨z,hz⟩ := v.index.part.initial (.bar u (barId one))
    have fp : G.fp z = [.bar u (barId one)] := by rw [Exec.fp,hz]
    have same {e} (h : (rota one u T).On () e) : G.SameFp e z := fun l => by rw [Exec.In,Exec.In,(word h).2,fp]
    refine ⟨z,⟨⟨_,by rw [Exec.In,fp]; exact List.mem_singleton.2 rfl⟩,by simp [Exec.Writes,hz],
      by simp [Exec.Reads,Exec.acc?,hz],?_,fun _ p => same (.inl p),fun _ _ _ => .inl ⟨_,_,hz⟩⟩,?_,fun _ _ q => same (.inr ⟨_,q⟩)⟩
    · rintro a wr ⟨l,atA,atZ⟩
      rw [Exec.In,fp,List.mem_singleton] at atZ
      subst l
      by_cases fresh : G.IsInit a
      · obtain ⟨l,x,ha⟩ := fresh
        simp only [Exec.In,Exec.fp,ha,List.mem_singleton] at atA
        subst l
        exact .inr (.inl (v.index.part.events.init_unique ha hz))
      /- The one write of a use's record is its arrival. -/
      obtain ⟨t,m,r,pos,row,hit⟩ := Touch.write v.index.atName wr atA fresh
      have le : m ≤ live t := by
        by_contra! past
        obtain ⟨o,_,_,bad⟩ := T.reach.stray a t m _ pos past wr atA
        cases bad
      obtain ⟨rfl,sits,n,lt,did⟩ := uses_only (T := T) le row hit
      obtain ⟨mt,x,w,rfl⟩ := did.use sits
      obtain ⟨k,j,x',occ,wr,mem,name,_⟩ := staged_write v row rfl pos wr atA
      obtain ⟨c,hc,op,at_⟩ := did.slot
      refine .inr (.inr ⟨n,t,mem_sitting.mpr ⟨rfl,sits⟩,lt,m,c,le,hc,op,at_,name.trans ?_⟩)
      rcases k with _|_|_|_|k <;> rcases j with _|_|j <;> simp [syncEvs,meetEv,Named.arrival,Named.pass] at occ <;> first
        | rfl
        | (subst occ; simp [Warp.env_meet] at mem; done)
        | (subst occ; cases wr)
    rw [Exec.wv,hz]
    change Val.bar ⟨[],0,(0,none),0⟩ = _
    simp [Batch.state,Batch.arrivals,rota]
  · rintro ⟨⟩ n t e ⟨sits,_,h⟩
    obtain ⟨_,_,_,_,_,_,ev⟩ := seat_arrived T (mem_sitting.mp sits).2 h
    rw [Exec.upd?,Exec.acc?,ev]
    change some (Upd.bar (quota one,none) 0 (quota one) 1) = some (Upd.bar (quota one,none) 0 (((rota one u T).batch () n).arrivals (sitting ℓ one u)) 1)
    rw [total]
  · rintro ⟨⟩ _ e ⟨t,n,sits,rfl,lt,h⟩
    obtain ⟨m,a,w,q,ev,evq,arr,ord⟩ := seat_waited T (mem_sitting.mp sits).2 h
    refine ⟨_,t,q,rfl,⟨sits,lt,arr⟩,ord,.strong .acquire .cta,w,.inl ?_⟩
    rw [Exec.acc?,ev]
    simp [Named.pass,Exec.rv,Exec.acc?,evq,Named.arrival,Op.mapR,Op.rv?]
  · rintro ⟨⟩ n t e ⟨mem,lt,h⟩
    have sits := (mem_sitting.mp mem).2
    obtain ⟨m,r,a,le,did,name,ev⟩ := seat_arrived T sits h
    /- The use before was passed, its wait returned. -/
    obtain ⟨c,hc,op,at_⟩ := did.slot
    obtain ⟨m₀,r₀,less,did₀⟩ := before T le hc ((visit_iff (visit_line one t n)).mpr ⟨one,sits,n,by omega,rfl⟩) (by rw [at_]; exact visit_lt (Nat.lt_succ_self n) lt)
    obtain ⟨mt,a',w',shape⟩ := did₀.use sits
    obtain ⟨d,hd,op',at'⟩ := did₀.slot
    have held : Project.Held G t m e := .object ev (by rw [Exec.obj,Exec.acc?,ev]; rfl) (by rw [Exec.Reads,Exec.acc?,ev]; rfl)
    obtain ⟨q,hq,evq,prior⟩ := v.index.prior held less did₀.row (k := 3) (v := Named.pass (.bar t.1.val (barId one)) a'.phase w') (by rw [shape]; rfl)
    exact .direct ⟨t,n,mem,rfl,by omega,m₀,d,less.le.trans le,hd,op',at',hq⟩ (prior (.inl (by rw [Exec.blocks,Exec.acc?,evq]; rfl)))
  · intro w n
    have pos : 0 < quota one := by cases one <;> decide
    have card := sitting_card (one := one) T.host hu
    exact Batch.uniform_balanced (sitting ℓ one u) 1 Nat.one_pos (by omega) _ _ (.inr (by change quota one = _; omega))
  rintro ⟨⟩ n t n' s e ⟨_,lt,m,c,_,hc,_,at_,name⟩ ⟨_,lt',m',c',_,hc',_,at',name'⟩
  obtain ⟨rfl,rfl,_⟩ := Name.own.inj (name.symm.trans name')
  obtain rfl := Option.some.inj (hc.symm.trans hc')
  refine ⟨?_,rfl⟩
  have irr {a b : Nat} (l : visit one t a < visit one t b) (e : visit one t a = visit one t b) : False := Spot.irrefl _ (e ▸ l)
  rcases Nat.lt_trichotomy n n' with l | l | l
  · exact (irr (visit_lt l lt') (at_.symm.trans at')).elim
  · exact l
  · exact (irr (visit_lt l lt) (at'.symm.trans at_)).elim

end Lachesis.Fp4
