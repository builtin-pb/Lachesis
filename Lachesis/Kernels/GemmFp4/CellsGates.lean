import Kernels.GemmFp4.CellsOrder
/-! # Passing control of accumulator cells through both barriers -/
namespace Lachesis.GemmFp4.Cells
open Front Static Warp Exec Stall
open Flow (Took State)
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

variable {ℓ : KLaunch} {E : Type} {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {nm : E → Name (Thread ℓ) Loc}
  (adm : ℓ.Admits text.program) (h : Contract ℓ text.program)
  (hr : (ℓ.prog text.program).Runs runs) (hx : (ℓ.prog text.program).Executes runs G) (ad : G.Admitted)
  (key : ∀ e, (ℓ.prog text.program).evAt runs (nm e) = some ((G.ev e).mapE nm))
  (inj : Function.Injective nm)
  (total : ∀ v, ((ℓ.prog text.program).evAt runs v).isSome → ∃ e, nm e = v)
  {s t t' : Thread ℓ} {i i' k k' q q' j j' n n' m m' u a b : Nat} {p p' : Spot}
  {e f g g' x y w : E} {o o' : AsyncOp} {X Y : Access Loc E .unit} {r r' : StepOut Loc}

  {y' : Access Loc E .unit} {z : Ev Loc}

include hx in
theorem tc_path {a b : E} {o o' : Fence} {k k' : Nat} (ha : G.ev a = .own t (t,m) k (.fence o)) (hb : G.ev b = .own t (t,n) k' (.fence o')) (lt : m < n)
    (oa : o = .tcAfter ∨ o = .tcBefore) (ob : o' = .tcAfter ∨ o' = .tcBefore) : G.BasePath a b :=
  Exec.CausalPo.base (.of (hx.upTo.order ha hb (.inl lt)) (.inl (by rcases oa with rfl | rfl <;> rcases ob with rfl | rfl <;> simp [Exec.tcgen05,ha,hb])) (Exec.allocator_fence ha))

/-- What comes to a before-fence of `tcgen05`'s, or to a commit's signal, comes to the after-fence that this one reaches. -/
theorem crossed (h : G.BaseCause x e) (cell : ∃ l, G.In x l ∧ G.space l = .tmem) (hop : G.TcSync e f) : G.BaseCause x f :=
  h.trans (.single (.inr (.inr (.inl ⟨hop,cell⟩))))

/-! ## From a multiply to the epilogue -/

include adm h hr hx ad key inj total
/-- **The fence behind an epilogue lane's wait for a turn's accumulator has received that turn's commit.** -/
theorem received (a : Did runs s ⟨1,i,0,0,725⟩ n r) (hf : G.ev f = .own s (s,n) 0 (.fence .tcAfter)) (low : kind s < 4) :
    ∃ t m c g e, Lead t (wins ℓ t) ∧ pair t = pair s ∧ Did runs t (closing i 628) m c ∧ G.ev g = .own t (t,m) 0 (.issue .commit) ∧
      G.issueOf e = some g ∧ G.TcSync e f := by
  classical
  have made := made_epilogue (win := wins ℓ s) low a.inside
  obtain ⟨slot,hs,_,sp⟩ := a.slot
  have ask : Asks ℓ (.accFull s.1) (i+1) s (opening i 724) := ⟨low,rfl,i,rfl,rfl⟩
  obtain ⟨q,n',wq,lt,o,sc,y,evq⟩ := (Window.full hx).waited adm h hr ad (name := nm)
    (fun _ => le_rfl) (w := .accFull s.1) (mem_ctas h s) ask made.1 hs (List.getElem?_eq_some_iff.mp a.row).1.le (by rw [sp];earlier)
  obtain ⟨t,p,ref,m,c,e,pay,did,ne,car⟩ := handed adm h hr hx ad key inj wq
    (Nat.lt_succ_self i) (z := (0,628)) (by simp [due])
  obtain ⟨k4,r0,pz,rfl,rfl⟩ := pay
  obtain ⟨sg,g,z,ns,_,issue,sig⟩ := did.commits h key total (off := GemmFp4.accFull)
    (fun _ => rfl) (by decide) (by decide) (show s.1.val % 2 < 2 by omega)
  obtain rfl : sg = e := inj (ns.trans ne.symm)
  rw [show 2 * pair t + s.1.val % 2 = s.1.val by rw [pz]; exact own_eq s] at sig
  have here : G.ctaOf sg = G.ctaOf q := by rw [signal_cta hx issue sig,hx.own_cta evq];rfl
  have moral := MorallyStrong.of_strong (G := G) (a := sg) (b := q)
    (by rw [strong,scope?,acc?,sig];rfl) (by rw [strong,scope?,acc?,evq];rfl)
    here (by rw [proxy,proxy,sig,evq];rfl) (by rw [Exec.fp,Exec.fp,sig,evq];rfl)
  exact ⟨t,m,_,g,sg,⟨k4,r0,did.won (by decide : 628 ∈ single)⟩,pz,did,issue,by rw [Exec.issueOf,sig],
    by simp [Exec.tcBeforeFence,Exec.issueOf,Exec.asyncOp,sig,issue],by rw [Exec.tcAfterFence,hf],sg,q,.inl rfl,
    car moral,by rw [Exec.blocks,Exec.acc?,evq]; rfl,hx.upTo.order evq hf (.inl lt)⟩

/-- What a commit reports, of the lead's units. -/
theorem filled (lead : Lead t (wins ℓ t)) (did : Did runs t p m r) (before : p < closing i 628) {o : AsyncOp} (hg : G.ev g = .own t (t,m) 0 (.issue o))
    (done : o.committed = true) (ev : G.ev x = .unit g y') (data : G.obj x = false) (cell : ∃ l, G.In x l ∧ G.space l = .tmem)
    (a : Did runs s ⟨1,i,0,0,725⟩ n r') (hf : G.ev f = .own s (s,n) 0 (.fence .tcAfter)) (low : kind s < 4) (same : pair t = pair s) : G.BaseCause x f := by
  obtain ⟨t',m',c,g',e,lead',same',com,iss,he,hop⟩ := received adm h hr hx ad key inj total a hf low
  obtain rfl := lead_one lead lead' (same.trans same'.symm)
  exact crossed (Exec.CompletedBy.reach (Exec.Issued.reported (i := g) (j := g') ⟨by rw [Exec.issueOf,ev],by rw [Exec.asyncOp,hg]⟩ data done
    (hx.upTo.order hg iss (.inl (did.lt com before))) (by rw [Exec.asyncOp,iss]) he)) cell hop

/-! ## From the epilogue to a later turn -/

/-- **What an epilogue lane brings to its before-fence of a turn comes to the after-fence of every step of every later turn.** -/
theorem given (a : Did runs t ⟨1,i',1,k',467⟩ n r) (hf : G.ev f = .own t (t,n) 0 (.fence .tcAfter)) (warp : kind t = 4) (first : rank t = 0)
    (low : kind s < 4) (same : pair s = pair t) (lt : i < i') : ∃ m r' b, Did runs s ⟨1,i,1,1,754⟩ m r' ∧ G.ev b = .own s (s,m) 0 (.fence .tcBefore) ∧
      G.TcSync b f := by
  have here := a.inside
  obtain ⟨n',r₁,less,b⟩ := a.prior adm h hr hx ad (made_mma warp first here).1 (by earlier)
  obtain ⟨σ,τ,run⟩ := b.took
  change Took _ _ (GemmFp4.wait .relaxed .cluster 422 (place (rank t) GemmFp4.accEmpty) ((i'+1)%2)) _ _ at run
  obtain ⟨_,y,shape⟩ := wait_steps (h.mbar (t := t) .own (by decide : GemmFp4.accEmpty + 8 ≤ 228352) (by decide)) run
  have bit : ((i'+1)%2%2 == 1) = (i'%2 == 0) := by rw [Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq];omega
  rw [bit,← home_even first] at shape
  obtain ⟨q,evq⟩ := hx.own_event (t:=t) (i:=n') (k:=1) (j:=0)
    (x := .acc ⟨(Word.accEmpty (pair t)).fp,.read (.strong .relaxed .cluster)
      (.wait (.parity ((i'%2) == 0))) y⟩)
    (by rw [ownAt,b.row,Option.bind_some,shape];rfl)
  have lane := Stage.low_warp h low
  have ask : Asks ℓ (.accEmpty (pair t)) i' t (opening i' 455) := ⟨warp,first,rfl,.inl ⟨here,rfl⟩⟩
  obtain ⟨s',p,ref,m,c,e,pay,did,ne,car⟩ := handed adm h hr hx ad key inj
    (b.wait (b := .accEmpty (pair t)) (h.pair_lt t) ask evq) lt (z := (rank s,s.2.val)) (by simp [due,rank_lt s,lane])
  obtain ⟨p1,p2,p3,rfl,rfl⟩ := pay
  obtain rfl : s' = s := Prod.ext (Fin.ext (by rw [← own_eq s',← own_eq s,p1,p2,same])) (Fin.ext p3)
  obtain ⟨σ,τ,run⟩ := did.took
  obtain ⟨val,rfl⟩ := arrival_record (h.mbar (t := s') (.pair 0 (by decide))
    (by decide : GemmFp4.accEmpty + 8 ≤ 228352) (by decide)) (by decide : 0 < 2^32) run
  have eve := Prog.ev_own key (show nm e = .own s' m 0 0 from ne)
    (x := .acc ⟨bytes (2*pair s'+0) GemmFp4.accEmpty 8,.rmw (.strong (.relaxed,.relaxed) .cluster) (.mb 1 0) (some .ret) val⟩)
    (by rw [ownAt,did.row];rfl)
  obtain ⟨m',r₂,less',d⟩ := did.prior adm h hr hx ad (made_epilogue (win := wins ℓ s') low (same ▸ here |> lt.trans)).2.2.2.1 (by earlier)
  obtain ⟨b',_,hb⟩ := d.fence key total fun _ => rfl
  rw [same,Nat.add_zero] at eve
  have clu : G.cluOf e = G.cluOf q := by
    obtain ⟨_,_,_,_,_,_,clu,_⟩ := hx.upTo
    rw [cluOf,cluOf,hx.own_cta eve,hx.own_cta evq,clu]
    exact h.clu_same same
  have moral : G.MorallyStrong e q := by
    refine Exec.MorallyStrong.of_acc eve evq (.inr ⟨?_,?_⟩) <;> simp [Exec.ScopeIncludes,Exec.scope?,Exec.acc?,eve,evq,Op.scope?,Op.mapR,clu]
  exact ⟨m',r₂,b',d,hb,by rw [Exec.tcBeforeFence,hb]; rfl,by rw [Exec.tcAfterFence,hf],e,q,.inr (hx.upTo.order hb eve (.inl less')),car moral,by rw [Exec.blocks,Exec.acc?,evq]; rfl,
    hx.upTo.order evq hf (.inl less)⟩

/-- So a multiply's or a copy's work comes to the steps of every later turn. -/
theorem passed_on (lead : Lead t (wins ℓ t)) (did : Did runs t p m r) (before : p < closing i 628) {o : AsyncOp} (hg : G.ev g = .own t (t,m) 0 (.issue o))
    (done : o.committed = true) (ev : G.ev x = .unit g y') (data : G.obj x = false) (cell : ∃ l, G.In x l ∧ G.space l = .tmem)
    (a : Did runs t ⟨1,i',1,k',467⟩ n r') (hf : G.ev f = .own t (t,n) 0 (.fence .tcAfter)) (lt : i < i') : G.BaseCause x f := by
  let s : Thread ℓ := (t.1,⟨0,by rw [h.threads]; decide⟩)
  have low : kind s < 4 := by rw [lane_zero (t := s) rfl]; decide
  obtain ⟨m₁,r₁,b,d,hb,hop⟩ := given adm h hr hx ad key inj total a hf lead.warp lead.first (s := s) low rfl lt
  obtain ⟨m₂,r₂,less,d₂⟩ := d.prior adm h hr hx ad (made_epilogue (win := wins ℓ s) low d.inside).2.1 (by earlier)
  obtain ⟨f',_,hf'⟩ := d₂.fence key total fun _ => rfl
  exact crossed ((filled adm h hr hx ad key inj total lead did before hg done ev data cell d₂ hf' low rfl).path (tc_path hx hf' hb less (.inl rfl) (.inr rfl))) cell hop

omit inj in
/-- The wait of an epilogue lane for its loads. -/
theorem _root_.Lachesis.GemmFp4.Did.reports (a : Did runs s p m r) (call : ∀ x, callAt s p x = .tcWait false) : ∃ c, G.ev c = .own s (s,m) 2 (.asyncWait (.tc false)) := by
  obtain ⟨σ,τ,told,pick,step⟩ := a.took
  rw [call,Instr.step] at step
  have quiet := quiet_row adm h hr hx ad a.row
  rcases meetStep_cases step with ⟨_,rfl,_⟩|⟨_,rfl,_⟩
  · exact (a.own key total (k := 2) (j := 0) (x := .asyncWait (.tc false)) rfl).imp fun _ => And.right
  cases quiet

/-- An epilogue lane's loads up to a turn's second strip come to every step of every later turn. -/
theorem loaded_on (low : kind s < 4) (did : Did runs s p m r) (before : p < ⟨1,i,1,1,753⟩) (hg : G.ev g = .own s (s,m) 0 (.issue .tcLd))
    (ev : G.ev x = .unit g y') (data : G.obj x = false) (cell : ∃ l, G.In x l ∧ G.space l = .tmem) (warp : kind t = 4) (first : rank t = 0) (same : pair s = pair t)
    (a : Did runs t ⟨1,i',1,k',467⟩ n r') (hf : G.ev f = .own t (t,n) 0 (.fence .tcAfter)) (lt : i < i') : G.BaseCause x f := by
  obtain ⟨m₁,r₁,b,d,hb,hop⟩ := given adm h hr hx ad key inj total a hf warp first low same lt
  obtain ⟨m₂,r₂,less,d₂⟩ := d.prior adm h hr hx ad (made_epilogue (win := wins ℓ s) low d.inside).2.2.1 (by earlier)
  obtain ⟨c,hc⟩ := d₂.reports adm h hr hx ad key total fun _ => rfl
  exact crossed ((Exec.ld_reports ⟨by rw [Exec.issueOf,ev],by rw [Exec.asyncOp,hg]⟩ data (hx.upTo.order hg hc (.inl (did.lt d₂ before))) hc).reach.path
    (Exec.tc_wait_order hc hb (hx.upTo.order hc hb (.inl less))).base) cell hop

/-! ## To the free -/

omit inj in
/-- **An epilogue lane's loads come to the free of its CTA's cells**, through its last wait, its before-fence and barrier 1. -/
theorem loaded_free (low : kind s < 4) (did : Did runs s p m r) (part : p.part = 1) (hg : G.ev g = .own s (s,m) 0 (.issue .tcLd))
    (ev : G.ev x = .unit g y') (data : G.obj x = false) (zero : kind t = 0) (cta : s.1.val = t.1.val) (a : Did runs t (farewell t 881) n r')
    (hf : G.ev f = .own t (t,n) k' z) (sync : G.allocator f = true) : G.BaseCause x f := by
  have sits {t : Thread ℓ} (low : kind t < 4) : Sits true t := low
  have last (t : Thread ℓ) : visit true t (16 * turns ℓ (pair t)) = farewell t 873 := by simp [visit]
  have uses' (t : Thread ℓ) : 16 * turns ℓ (pair t) < uses true t := by simp [uses]
  have pairs : pair s = pair t := by unfold pair; rw [cta]
  have t0 : kind t < 4 := by omega
  obtain ⟨n',r₁,less,b⟩ := a.prior adm h hr hx ad ((visit_iff (by decide : 873 ∈ barLines)).mpr ⟨true,sits t0,_,uses' t,(last t).symm⟩) (by earlier)
  rw [← last t] at b
  obtain ⟨m₁,r₂,e,w,_,_,d,he,hw,te,tw,path⟩ := b.passed adm h hr hx ad (sits t0) (uses' t) cta (sits low)
  rw [show visit true s (16 * turns ℓ (pair t)) = farewell s 873 by rw [← pairs,last]] at d
  obtain ⟨m₂,r₃,less₂,d₂⟩ := d.prior adm h hr hx ad (made_leave (win := wins ℓ s) low).2 (by earlier)
  obtain ⟨m₃,r₄,less₃,d₃⟩ := d₂.prior adm h hr hx ad (made_leave (win := wins ℓ s) low).1 (by earlier)
  obtain ⟨b',_,hb⟩ := d₂.fence key total fun _ => rfl
  obtain ⟨c,hc⟩ := d₃.reports adm h hr hx ad key total fun _ => rfl
  have first : p < farewell s 869 := by rw [Spot.lt_def]; exact .inl (by rw [part]; exact Nat.lt_succ_self 1)
  have start : G.BasePath c e := (Exec.tc_wait_order hc hb (hx.upTo.order hc hb (.inl less₃))).base.trans
    (Exec.path_plain (hx.upTo.order hb he (.inl less₂)) (.inr ⟨_,_,_,hb⟩) te)
  exact ((Exec.ld_reports ⟨by rw [Exec.issueOf,ev],by rw [Exec.asyncOp,hg]⟩ data (hx.upTo.order hg hc (.inl (did.lt d₃ first))) hc).reach.path
    (start.trans path)).to_allocator (hx.upTo.order hw hf (.inl less)) (Exec.not_allocator tw) sync

/-- The lead's work of a turn comes to the free of either CTA's cells. -/
theorem filled_free (lead : Lead t (wins ℓ t)) (did : Did runs t p m r) (before : p < closing i 628) (hi : i < turns ℓ (pair t)) {o : AsyncOp}
    (hg : G.ev g = .own t (t,m) 0 (.issue o)) (done : o.committed = true) (ev : G.ev x = .unit g y') (data : G.obj x = false)
    (cell : ∃ l, G.In x l ∧ G.space l = .tmem) (zero : kind s = 0) (same : pair t = pair s) (a : Did runs s (farewell s 881) n r')
    (hf : G.ev f = .own s (s,n) k' z) (sync : G.allocator f = true) : G.BaseCause x f := by
  have low : kind s < 4 := by omega
  obtain ⟨m₁,r₁,less,d⟩ := a.prior adm h hr hx ad (made_epilogue (win := wins ℓ s) low (same ▸ hi)).2.1 (by earlier)
  obtain ⟨f',_,hf'⟩ := d.fence key total fun _ => rfl
  exact (filled adm h hr hx ad key inj total lead did before hg done ev data cell d hf' low same).to_allocator (hx.upTo.order hf' hf (.inl less)) (Exec.allocator_fence hf') sync

end Lachesis.GemmFp4.Cells
