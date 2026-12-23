import Proofs.Snapshot.Fp4Gemm.EndsLeak
import Proofs.Snapshot.Fp4Gemm.CellsSettled

/-! # Every access for another CTA lies within that CTA's life

What reaches the other CTA of a pair is a payment, a load of the ring, the matrix unit's work, and what warp 0 does when the
pair allocates together. Each starts past the cluster barrier. A payment is waited for in the word's CTA. The lead's commit at a
step's end reports its work of the step to both CTAs, and what it waited for before, the loads (`Done.committed`,
`Done.landed`). What warp 0 did comes before its arrival at the other CTA's last barrier (`Done.closes`). -/
namespace Lachesis.Fp4
open Front Static Project Warp Protocol
open Flow (Term Valuation State Took)

variable {ℓ : KLaunch} {E : Type} {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {v : View ℓ runs G} {wins : Thread ℓ → Bool} {T : Tale v (fun t => (runs t).length) wins} {t t' s : Thread ℓ}
  {p : Spot} {N q m n k u o : Nat} {r : StepOut Loc} {e i y : E} {x : Ev Loc} {op : AsyncOp} {l : Loc}

/-- An access completes before what reports it. -/
theorem completed (h : G.CompletedBy y e) (one : ¬(G.Reads y ∧ G.Writes y)) : G.Before y e := .single (.inl (.inr (.inr (.inl ⟨h,one⟩))))

/-- The lead's last commit of a step, as CTA `u` of its pair sees it. -/
theorem Done.commit (D : Done T) (w4 : kind t = 4) (r0 : rank t = 0) (win : wins t) (lt : N < turns ℓ (pair t) * steps ℓ) (hu : u / 2 = pair t) :
    ∃ m r e j, Did T t (inStep ℓ N 611) m r ∧ G.ev j = .own t (t,m) 0 (.issue .commit) ∧ G.issueOf e = some j ∧ Seen T u e := by
  have made : Made t (wins t) (inStep ℓ N 611) := (made_ring T.host (p := inStep ℓ N 611) (by decide : 611 ∈ ringLines)).mpr ⟨N,lt,rfl,.inr ⟨w4,r0,.inr ⟨win,.inl rfl⟩⟩⟩
  obtain ⟨m,r,e,a,name,seen⟩ := D.paid (w := .empty u (N % 5)) (n := N / 5) (z := (0,611)) (ref := .unit (u % 2) 0)
    ⟨by have := T.host.pair_lt t; omega,Nat.mod_lt _ (by decide)⟩ (by simp [due]) ⟨w4,r0,hu.symm,by rw [Nat.div_add_mod],rfl⟩ made
  obtain ⟨j,z,issue,ev⟩ := a.commits commit_call (by unfold empty'; omega) (by unfold empty'; omega) name (Nat.mod_lt _ (by decide))
  exact ⟨m,r,e,j,a,issue,by rw [Exec.issueOf,ev],seen⟩

/-- **The matrix unit's work of a step is done before a wait of either CTA.** -/
theorem Done.committed (D : Done T) (w4 : kind t = 4) (r0 : rank t = 0) (win : wins t) (lt : N < turns ℓ (pair t) * steps ℓ) (hu : u / 2 = pair t)
    (a : Did T t (inStep ℓ N q) m r) (early : q < 611) (issue : G.ev i = .own t (t,m) 0 (.issue op)) (com : op.committed) (unit : G.issueOf y = some i)
    (data : G.obj y = false) (one : ¬(G.Reads y ∧ G.Writes y)) : Seen T u y := by
  obtain ⟨m',r',e,j,b,issue',unit',seen⟩ := D.commit w4 r0 win lt hu
  exact seen.of (completed (Exec.Issued.reported ⟨unit,by rw [Exec.asyncOp,issue]⟩ data com
    (v.index.part.events.order issue issue' (.inl (a.lt b (step_lt (.inr ⟨rfl,early⟩))))) (by rw [Exec.asyncOp,issue']) unit') one)

/-- **A load lands before a wait of the CTA it fills.** -/
theorem Done.landed (D : Done T) (w5 : kind t = 5) (win : wins t) (lt : N < turns ℓ (pair t) * steps ℓ) {s : E} (F : Fill T t N q m y i s) : Seen T (other t) y := by
  have h := T.host
  -- The lead waits for the load's signal, then commits to both CTAs.
  obtain ⟨t₀,cta,lane⟩ := lane h (u := 2 * pair t) (by have := h.pair_lt t; omega) (l := 128) (by decide)
  obtain ⟨t',cta',warp,win'⟩ := T.picks.some' t₀
  have same : pair t' = pair t := by unfold pair at *; omega
  have r0 : rank t' = 0 := by unfold rank; omega
  have w4 : kind t' = 4 := by unfold kind; rw [warp,lane]; rfl
  have lt' : N < turns ℓ (pair t') * steps ℓ := by rw [same]; exact lt
  obtain ⟨m',r',e,j,b,issue,unit,seen⟩ := D.commit (u := other t) w4 r0 win' lt' (by have := rank_lt t; unfold other; omega)
  obtain ⟨m₁,r₁,w,odd,z,a,name,ev,_⟩ := b.gated D.toWhole (by decide) w4 r0 lt'
  have acq : G.acq w := by rw [Exec.acq,Exec.acc?,ev]; rfl
  have blocks : G.blocks w := by rw [Exec.blocks,Exec.acc?,ev]; rfl
  have first := (F.carried D.toWhole w5 win a w4 r0 same rfl le_rfl name).before
  have po := v.index.part.events.order ev issue (.inl (a.lt b (step_lt (.inr ⟨rfl,by decide⟩))))
  exact seen.of ((completed F.done fun no => F.writes.2.1 no.1).trans ((first.tail (.inl (.inl ⟨.inl blocks,po,.inl acq⟩))).tail (.inl (.inr (.inl unit)))))

/-- **Warp 0's arrival at the other CTA's last barrier reaches an exit there.** -/
theorem Done.closes (D : Done T) (w0 : kind t = 0) : ∃ m r a x e, Did T t (farewell t 878) m r ∧ G.ev a = .own t (t,m) 0 x ∧ G.tcgen05 a = false ∧
    G.IsExit e ∧ G.ctaOf e = other t ∧ G.BasePath a e := by
  have h := T.host
  have rl := rank_lt t
  have hu : other t < 2 * crowd ℓ := by have := h.pair_lt t; unfold other; omega
  obtain ⟨s,cta,ls⟩ := lane h hu (l := 0) (by decide)
  have k0 : kind s = 0 := by unfold kind; rw [ls]; rfl
  have made {t : Thread ℓ} (w0 : kind t = 0) {q : Nat} (hq : q = 878 ∨ q = 879) : Made t (wins t) (farewell t q) :=
    (made_iff (show q ∈ control by rcases hq with rfl | rfl <;> decide)).mpr (.inr (.inr ⟨rfl,by
      change (role t (wins t)).inTail q = true
      rcases hq with rfl | rfl <;> simp [Role.inTail,role,w0]⟩))
  obtain ⟨n,r',b⟩ := D.did (made k0 (.inr rfl))
  obtain ⟨w,odd,y,name,ev⟩ := b.wait D.toWhole (o := .acquire) (sc := .cluster) (d := 848) (off := paired) (b := 0) (fun _ => rfl) (by decide) (by decide)
  have real : Word.Real ℓ (.paired (other t)) := hu
  have near : pair t = other t / 2 ∧ rank t = 1 - other t % 2 := by unfold other; omega
  have tid : t.2.val < 32 := by unfold kind at w0; split_ifs at w0 <;> omega
  obtain ⟨m,r,a,c,na,path⟩ := carried_by D.toWhole (w := .paired (other t)) (n := 1) (k := 0) (z := (0,t.2.val)) (t' := t) (p' := farewell t 878) (ref := .own 0 0) real
    ⟨k0,cta,rfl,rfl⟩ b name Nat.one_pos (by simp [due,tid]) ⟨rfl,near.1,near.2,rfl,rfl,rfl⟩ fun one => absurd (show 878 ∈ single from one) (by decide)
  have run := c.took
  change Took _ _ (.arrive (.strong (.relaxed,.release) .cluster) .cluster 847 (.imm (place (1 - rank t) paired)) (.imm 1) (.imm 0)) _ _ at run
  obtain ⟨x,_,rfl,_⟩ := Shape.arrive (h.mbar (.pair _ (by omega)) (by decide) (by decide)) run
  have ea := v.index.own na c.row (k := 0) (j := 0) rfl
  have clu := own_clu v h ea ev (show pair t = pair s by rw [near.1,← cta]; rfl)
  rw [show s.1.val = 2 * pair t + (1 - rank t) from cta] at ev
  have strong : G.MorallyStrong a w := Exec.MorallyStrong.of_acc ea ev (.inr ⟨by rw [Exec.ScopeIncludes,Exec.scope?,Exec.acc?,ea]; exact clu,
    by rw [Exec.ScopeIncludes,Exec.scope?,Exec.acc?,ev]; exact clu.symm⟩)
  have writes : G.Writes a := by rw [Exec.Writes,Exec.acc?,ea]; rfl
  have sync := LemSync.handoff_sync writes (by rw [Exec.rel,Exec.acc?,ea]; rfl) ev (by rw [Exec.acq,Exec.acc?,ev]; rfl) (path.observes strong) strong
  obtain ⟨e,n',he,home,po⟩ := D.exits b (show 879 ≠ 883 by decide) ev
  exact ⟨m,_,a,_,e,c,ea,by rw [Exec.tcgen05,ea],⟨_,_,_,he⟩,home.trans cta,
    (sync.base (LemSync.not_restrictedFence_of_writes writes) (Exec.not_restrictedFence_acc ev)).trans
      (Exec.CausalPo.ordinary po (by rw [Exec.tcgen05,ev]) (by rw [Exec.tcgen05,he])).base⟩

/-- What a lane of warp 0 did when the pair allocated comes before an exit of the other CTA. -/
theorem Done.joined (D : Done T) (w0 : kind t = 0) (a : Did T t Valid.grantSpot m r) (hy : G.ev y = .own t (t,m) k x) (kind : G.tcgen05 y = false ∨ G.allocator y) :
    ∃ e, G.IsExit e ∧ G.ctaOf e = other t ∧ G.BaseOrBefore y e := by
  obtain ⟨n,r',b,x',e,c,hb,plain,exit,home,path⟩ := D.closes w0
  have po := v.index.part.events.order hy hb (.inl (a.lt c (by rw [Valid.grantSpot]; earlier)))
  refine ⟨e,exit,home,.inl ?_⟩
  rcases kind with ord | tc
  · exact Exec.BasePath.reach ((Exec.CausalPo.ordinary po ord plain).base.trans path)
  · exact (Exec.BaseCause.of_allocator po tc).path path

/-! ## Whose access it is -/

/-- An access past the cluster barrier starts within the life of either CTA of its pair. -/
theorem Did.begins (W : Whole T) (a : Did T t p m r) (late : heading 156 < p) (st : Standing (ℓ.prog program) runs G v.name l y t m r) (hu : u / 2 = pair t) :
    ∃ o, G.IsThread o ∧ G.ctaOf o = u ∧ G.BaseOrBefore o y := by
  obtain ⟨s,cta,_⟩ := lane T.host (u := u) (by have := T.host.pair_lt t; omega) (l := 0) (by decide)
  have near : pair s = pair t := by rw [← hu,← cta]; rfl
  suffices ∃ f k x, G.ev f = .own t (t,m) k x ∧ (y = f ∨ G.issueOf y = some f) by
    obtain ⟨f,k,x,hf,kind⟩ := this
    obtain ⟨o,th,home,before⟩ := a.started W late hf kind near
    exact ⟨o,th,home.trans cta,.inr before⟩
  cases st with
  | own _ ev => exact ⟨y,_,_,ev,.inl rfl⟩
  | unit _ _ ev ni =>
    obtain ⟨_,_,hi⟩ := a.ev ni
    exact ⟨_,_,_,hi,.inr (by rw [Exec.issueOf,ev])⟩

/-- **An access for another CTA lies within its life.** -/
theorem Done.remote (D : Done T) (far : G.Remote y l) : G.InLifetime (G.home l) y := by
  have W := D.toWhole
  have h := T.host
  obtain ⟨mem,at_,space,other'⟩ := far
  obtain ⟨_,_,_,_,_,_,_,spaces,homes,_⟩ := id v.index.part.events
  rw [spaces] at space
  rw [homes] at other' ⊢
  have real : ¬G.IsInit y := by
    rintro ⟨l',z,hy⟩
    rw [Exec.In,Exec.fp,hy,List.mem_singleton] at at_
    subst at_
    exact other' (by simp [Exec.originCta,Exec.ctaOf,Exec.thOf,hy,homes])
  obtain ⟨t,m,p,r,a,pos,st⟩ := place_at T mem real at_
  obtain ⟨_,hit⟩ := st.touch
  have mine : l.home ≠ t.1.val := fun e => other' (by
    refine Eq.trans ?_ e.symm
    cases st with
    | own _ ev => rw [Exec.originCta,ev]; exact own_cta v ev
    | unit _ _ ev ni => obtain ⟨_,_,hi⟩ := a.ev ni; rw [Exec.originCta,ev]; exact own_cta v hi)
  have live {u : Nat} (hu : u / 2 = pair t) (late : heading 156 < p) (ends : ∃ e, G.IsExit e ∧ G.ctaOf e = u ∧ G.BaseOrBefore y e) : G.InLifetime u y :=
    ⟨a.begins W late st hu,ends⟩
  have record {t' : Thread ℓ} {p' : Spot} {m' : Nat} {r' : StepOut Loc} (b : Did T t' p' m' r') (pos' : (v.name y).record = some (t',m')) : t' = t ∧ p' = p := by
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (pos.symm.trans pos'))
    obtain ⟨c,hc,_,e⟩ := a.slot; obtain ⟨c',hc',_,e'⟩ := b.slot
    exact ⟨rfl,by rw [← e,← e',Option.some.inj (hc.symm.trans hc')]⟩
  -- Whoever issued a unit has its record.
  have issuer {t' : Thread ℓ} {p' : Spot} {m' k : Nat} {r' : StepOut Loc} {i : E} {x : Ev Loc} (b : Did T t' p' m' r') (hi : G.ev i = .own t' (t',m') k x)
      (unit : G.issueOf y = some i) : t' = t ∧ p' = p := by
    refine record b ?_
    cases st with
    | own _ ev => rw [Exec.issueOf,ev] at unit; cases unit
    | unit _ _ ev ni => rw [Exec.issueOf,ev] at unit; cases unit; obtain ⟨_,_,hg⟩ := a.ev ni; cases hg.symm.trans hi; exact pos
  cases l with
  | byte n pl o =>
    rcases pl with _ | ⟨u,_ | _⟩
    · exfalso
      change program.V.spaceOf (.byte n none o) = _ ∨ program.V.spaceOf (.byte n none o) = _ at space
      unfold Vars.spaceOf at space
      split at space <;> rcases space with e | e <;> cases e
    swap
    · rcases space with e | e <;> cases e
    obtain ⟨b,d,_⟩ := a.names hit
    obtain rfl : n = "__dynamic_shmem__0" := by cases b <;> simp [Declared] at d; exact d
    change u ≠ t.1.val at mine
    change G.InLifetime u y
    rcases Nat.lt_or_ge o 104 with low | far
    · -- An mbarrier: a payment, which its CTA waits for.
      have act : G.Writes y ∨ G.obj y := (gauge_step W low mem real at_).imp (fun g => mem.resolve_left g.2.1) (·.1)
      obtain ⟨t',m',c,r',A,⟨_,_,_,_,_,home,_⟩ | ⟨w,n,z,ref,real',due,pay,name⟩ | ⟨_,_,b,_,fp⟩⟩ := traffic T act real at_ low
      · obtain ⟨rfl,_⟩ := Prod.mk.inj (Option.some.inj (pos.symm.trans A.pos)); exact (mine home).elim
      · obtain ⟨m₂,r₂,e,b,ne,seen⟩ := D.paid real' due pay A.made
        have me : Did T t' c.spot m' r' := ⟨A.row,⟨c,A.slot,A.op,rfl⟩,A.took,T.clean (List.getElem?_eq_some_iff.mp A.row).1⟩
        obtain ⟨rfl,_⟩ := b.same me
        obtain rfl := v.index.inj (ne.trans name.symm)
        obtain ⟨rfl,rfl⟩ := record me A.pos
        have fp := (Fp4.paid T (w := w) (n := n) (s := z) ⟨due,real',due,_,_,ref,pay,_,c,A.le,A.slot,A.op,rfl,name⟩).2
        obtain rfl : u = w.home := by rw [Exec.In,fp] at at_; exact (Word.mem_fp.mp at_).1
        have line := (by decide : ∀ q ∈ payLines, 156 < q) _ (pay.line due).1
        refine live pay.pair ?_ (D.outlived seen)
        earlier
      · obtain ⟨rfl,_⟩ := Prod.mk.inj (Option.some.inj (pos.symm.trans A.pos))
        rw [Exec.In,fp] at at_; exact (mine (octet_mem.mp at_).1).elim
    rcases array_access W far at_ mem real with ⟨t',N,q,m',i,s,F,lt,w5,win⟩ | ⟨t',N,q,m',i,U,lt,w4,r0,win⟩ | ⟨t',m',p',r',pos',b,home,_⟩
    · obtain ⟨_,_,e⟩ := F.span _ at_
      obtain ⟨rfl,_⟩ := octet_inj.mp e
      obtain ⟨_,b⟩ := F.did
      obtain ⟨rfl,rfl⟩ := issuer b F.issue F.unit
      refine live (by have := rank_lt t'; unfold other; omega) ?_ (D.outlived (D.landed w5 win lt F))
      earlier
    · obtain ⟨_,b⟩ := U.did
      obtain ⟨op,com,issue⟩ := U.issue
      obtain ⟨rfl,rfl⟩ := issuer b issue U.unit
      refine live U.near.1 ?_ (D.outlived (D.committed w4 r0 win lt U.near.1 b ((by decide : ∀ q ∈ feeds, q < 611) q U.feed) issue com U.unit U.access.mem
        fun no => U.reads no.2))
      earlier
    · obtain ⟨rfl,_⟩ := Prod.mk.inj (Option.some.inj (pos.symm.trans pos')); exact (mine home.symm).elim
  | cell u a' b =>
    change u ≠ t.1.val at mine
    change G.InLifetime u y
    obtain ⟨_,n,use⟩ := Cells.cover W at_ mem real
    rcases use.split with ⟨_,t₁,_,_,_,_,did,zero,even,home,name,ev⟩ | ⟨_,_,_,_,_,_,did,zero,home,name,ev⟩ | ⟨_,_,_,⟨_,_,_,_,_,_,_,low,home,did,issue,ev,_⟩ | ⟨t',i,k,n,q,o,Y,w,late,early,_,com,hu,M⟩⟩
    · obtain ⟨rfl,rfl⟩ := record did (by rw [name]; rfl)
      have u1 : u = other t₁ := by have := own_eq t₁; unfold other; omega
      exact live home (by earlier) (u1 ▸ D.joined (Cells.lane_zero zero) did ev (.inr (by simp [Exec.allocator,Exec.tcgen05,Exec.acc?,ev])))
    · obtain ⟨rfl,_⟩ := record did (by rw [name]; rfl); exact (mine home.symm).elim
    · obtain ⟨rfl,_⟩ := issuer did issue (by rw [Exec.issueOf,ev]); exact (mine home.symm).elim
    · obtain ⟨m',r',g,did,_,hg,ev⟩ := w.made
      have unit : G.issueOf y = some g := by rw [Exec.issueOf,ev]
      obtain ⟨rfl,rfl⟩ := issuer did hg unit
      have place := lap_step (ℓ := ℓ) (i := i) w.step n
      rw [Nat.div_add_mod] at place
      have lt : i * steps ℓ + k < turns ℓ (pair t') * steps ℓ :=
        calc i * steps ℓ + k < (i+1) * steps ℓ := by rw [Nat.succ_mul]; have := w.step; omega
          _ ≤ _ := Nat.mul_le_mul_right _ did.inside
      refine live hu (by earlier) (D.outlived (D.committed w.lead.warp w.lead.first w.lead.won lt hu (place ▸ did) early hg com unit
        (by rw [Exec.obj,Exec.acc?,ev]; exact M.data) fun ⟨rd,wr⟩ => M.one ?_))
      rw [Exec.Reads,Exec.acc?,ev] at rd; rw [Exec.Writes,Exec.acc?,ev] at wr; exact ⟨rd,wr⟩
  | hand u =>
    change u ≠ t.1.val at mine
    change G.InLifetime u y
    obtain ⟨g,i,site,_,run⟩ := hit.issued ((v.run t).step a.row)
    obtain ⟨c,hc,op,at'⟩ := a.slot
    have line : p.pc = 643 := by
      have := byte_line site hit run
      rw [(T.at_ (List.getElem?_eq_some_iff.mp a.row).1.le hc).1,at'] at this; exact this
    have w0 : kind t = 0 := by have made := a.made; locate made line with w; exact w.2
    obtain rfl := a.at_line.1 line
    obtain ⟨_,act⟩ := Exec.access_of mem real
    obtain ⟨t',_,m',_,_,_,⟨_,_⟩,_,name,ev,fp,home,what⟩ := Valid.does_at T W.total (l := .hand u) trivial act at_
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (pos.symm.trans (show _ = some (t',m') by rw [name]; rfl)))
    have u1 : u = other t := by have := own_eq t; have := rank_lt t; unfold other; omega
    refine live (by omega) (by rw [Valid.grantSpot]; earlier) (u1 ▸ D.joined w0 a ev (.inl ?_))
    rw [Exec.tcgen05,ev]
    rcases what with ⟨_,_,_,_,op⟩ | ⟨_,_,_,_,op⟩ <;> cases op <;> rfl
  | heap => rcases space with e | e <;> cases e
  | _ => rcases space with e | e <;> cases e

/-- **A complete execution ends well**: no access lies outside the life of the CTA it reaches, and nothing is held. -/
theorem ends (h : Host ℓ) (hr : (ℓ.prog program).Runs runs) (comp : (ℓ.prog program).Complete runs) (hx : (ℓ.prog program).Executes runs G)
    (ad : G.Admitted) : ¬G.OutsideLifetime ∧ ¬G.Leak := by
  obtain ⟨v,wins,T,D⟩ := done_tale h hr comp hx ad
  refine ⟨?_,no_leak D⟩
  rintro ⟨y,l,far | ⟨_,i,q,_,op⟩,out⟩
  · exact out (D.remote far)
  · unfold Exec.asyncOp at op
    split at op
    · cases op
      exact hx.noCancel (fun _ _ _ _ _ mem => (no_line mem).2 _ _ _ rfl) hr.1 _ _ _ _ (by assumption)
    · cases op

end Lachesis.Fp4
