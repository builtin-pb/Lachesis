import Proofs.Snapshot.Fp4Gemm.Ring
import Proofs.Snapshot.Fp8Gemm.Turns

/-! # How an accumulator goes round

A multiply's commit comes to the after-fence behind the epilogue's wait for its accumulator (`filled`). What an epilogue lane
brings to its before-fence comes, through its arrival at `accEmpty`, to the after-fence of every step of a later turn
(`given`): so do its loads, which it waited for, and the multiplies whose commit it received. At the end each lane's loads come
through barrier 1 to the free. -/
namespace Lachesis.Fp4.Cells
open Front Static Project Warp Protocol
open Flow (Term Valuation State Took)

variable {ℓ : KLaunch} {E : Type} {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {v : View ℓ runs G} {wins : Thread ℓ → Bool} {T : Tale v (fun t => (runs t).length) wins} {t s : Thread ℓ}
  {p : Spot} {m n i i' k k' : Nat} {r r' : StepOut Loc} {c e f g x y : E} {y' : Access Loc E .unit} {z : Ev Loc}

/-! ## A turn, and its lead -/

/-- A place of a turn is one of the launch's. -/
theorem _root_.Lachesis.Fp4.Did.inside {b q : Nat} (a : Did T t ⟨1,i,b,k,q⟩ m r) : i < turns ℓ (pair t) := by
  rcases made_legs.mp a.made with ⟨h,_⟩ | ⟨i',hi,⟨h,_⟩ | ⟨_,_,h,_⟩ | ⟨h,_⟩⟩ | ⟨h,_⟩ <;> injection h
  all_goals omega

/-- One pair has one lead. -/
theorem lead_one (T : Tale v (fun t => (runs t).length) wins) (a : Lead t (wins t)) (b : Lead s (wins s)) (h : pair t = pair s) : t = s := by
  have cta {t : Thread ℓ} : t.1.val = 2 * pair t + rank t := (own_eq t).symm
  have warp {t : Thread ℓ} (h : kind t = 4) : t.2.val / 32 = 4 := by unfold kind at h; split_ifs at h <;> omega
  exact T.picks.one t s (by rw [cta,cta (t := s),h,a.first,b.first]) (by rw [warp a.warp,warp b.warp]) a.won b.won

theorem lane_zero (h : t.2.val = 0) : kind t = 0 := by unfold kind; rw [h]; rfl

theorem mem_ctas (h : Host ℓ) (t : Thread ℓ) : t.1.val < 2 * crowd ℓ := t.1.isLt.trans_eq h.ctas

theorem tc_path (v : View ℓ runs G) {a b : E} {o o' : Fence} {k k' : Nat} (ha : G.ev a = .own t (t,m) k (.fence o)) (hb : G.ev b = .own t (t,n) k' (.fence o')) (lt : m < n)
    (oa : o = .tcAfter ∨ o = .tcBefore) (ob : o' = .tcAfter ∨ o' = .tcBefore) : G.BasePath a b :=
  Exec.CausalPo.base (.of (v.index.part.events.order ha hb (.inl lt)) (.inl (by rcases oa with rfl | rfl <;> rcases ob with rfl | rfl <;> simp [Exec.tcgen05,ha,hb])) (Exec.allocator_fence ha))

/-- What comes to a before-fence of `tcgen05`'s, or to a commit's signal, comes to the after-fence that this one reaches. -/
theorem crossed (h : G.BaseCause x e) (cell : ∃ l, G.In x l ∧ G.space l = .tmem) (hop : G.TcSync e f) : G.BaseCause x f :=
  h.trans (.single (.inr (.inr (.inl ⟨hop,cell⟩))))

/-! ## From a multiply to the epilogue -/

/-- **The fence behind an epilogue lane's wait for a turn's accumulator has received that turn's commit.** -/
theorem received (W : Whole T) (a : Did T s ⟨1,i,0,0,725⟩ n r) (hf : G.ev f = .own s (s,n) 0 (.fence .tcAfter)) (low : kind s < 4) :
    ∃ t m c g e, Lead t (wins t) ∧ pair t = pair s ∧ Did T t (closing i 628) m c ∧ G.ev g = .own t (t,m) 0 (.issue .commit) ∧
      G.issueOf e = some g ∧ G.TcSync e f := by
  classical
  have h := T.host
  have made := made_epilogue (win := wins s) low a.inside
  obtain ⟨n',r',lt,b⟩ := a.before made.1 (by earlier)
  obtain ⟨q,o,y,hq,evq⟩ := b.wait W (fun _ => rfl) (by decide : Fp4.accFull + 8 ≤ 228352) (by decide)
  obtain ⟨t,p,ref,m,c,e,pay,did,name,car⟩ := handed W (w := .accFull s.1) (n := i+1) (k := i) (s := (0,628)) (mem_ctas h s) ⟨low,rfl,i,rfl,rfl⟩ b hq
    (Nat.lt_succ_self i) (by simp [due])
  obtain ⟨k4,r0,pz,rfl,rfl⟩ := pay
  obtain ⟨g,z,issue,sig⟩ := did.commits (off := Fp4.accFull) (fun _ => rfl) (by decide) (by decide) name (Nat.mod_lt _ (by decide))
  rw [show 2 * pair t + s.1.val % 2 = s.1.val by rw [pz]; exact own_eq s] at sig
  exact ⟨t,m,_,g,e,⟨k4,r0,did.won (q := 628) rfl (by decide)⟩,pz,did,issue,by rw [Exec.issueOf,sig],by simp [Exec.tcBeforeFence,Exec.issueOf,Exec.asyncOp,sig,issue],by rw [Exec.tcAfterFence,hf],e,q,.inl rfl,
    car.observes (signal_pair sig evq ((signal_cta v issue sig).trans (own_cta v evq).symm)),by rw [Exec.blocks,Exec.acc?,evq]; rfl,
    v.index.part.events.order evq hf (.inl lt)⟩

/-- What a commit reports, of the lead's units. -/
theorem filled (W : Whole T) (lead : Lead t (wins t)) (did : Did T t p m r) (before : p < closing i 628) {o : AsyncOp} (hg : G.ev g = .own t (t,m) 0 (.issue o))
    (done : o.committed = true) (ev : G.ev x = .unit g y') (data : G.obj x = false) (cell : ∃ l, G.In x l ∧ G.space l = .tmem)
    (a : Did T s ⟨1,i,0,0,725⟩ n r') (hf : G.ev f = .own s (s,n) 0 (.fence .tcAfter)) (low : kind s < 4) (same : pair t = pair s) : G.BaseCause x f := by
  obtain ⟨t',m',c,g',e,lead',same',com,iss,he,hop⟩ := received W a hf low
  obtain rfl := lead_one T lead lead' (same.trans same'.symm)
  exact crossed (Exec.CompletedBy.reach (Exec.Issued.reported (i := g) (j := g') ⟨by rw [Exec.issueOf,ev],by rw [Exec.asyncOp,hg]⟩ data done
    (v.index.part.events.order hg iss (.inl (did.lt com before))) (by rw [Exec.asyncOp,iss]) he)) cell hop

/-! ## From the epilogue to a later turn -/

/-- **What an epilogue lane brings to its before-fence of a turn comes to the after-fence of every step of every later turn.** -/
theorem given (W : Whole T) (a : Did T t ⟨1,i',1,k',467⟩ n r) (hf : G.ev f = .own t (t,n) 0 (.fence .tcAfter)) (warp : kind t = 4) (first : rank t = 0)
    (low : kind s < 4) (same : pair s = pair t) (lt : i < i') : ∃ m r' b, Did T s ⟨1,i,1,1,754⟩ m r' ∧ G.ev b = .own s (s,m) 0 (.fence .tcBefore) ∧
      G.TcSync b f := by
  have h := T.host
  have here := a.inside
  obtain ⟨n',r₁,less,b⟩ := a.before (made_mma warp first here).1 (by earlier)
  obtain ⟨q,o,y,hq,evq⟩ := b.wait W (fun _ => rfl) (by decide : Fp4.accEmpty + 8 ≤ 228352) (by decide)
  have lane := Stage.low_warp h low
  have even : 2 * pair t = t.1.val := by have := own_eq t; omega
  obtain ⟨s',p,ref,m,c,e,pay,did,name,car⟩ := handed W (w := .accEmpty (pair t)) (n := i') (k := i) (s := (rank s,s.2.val)) (h.pair_lt t)
    ⟨warp,first,rfl,.inl ⟨here,rfl⟩⟩ b hq lt (by simp [due,rank_lt s,lane])
  obtain ⟨p1,p2,p3,rfl,rfl⟩ := pay
  obtain rfl : s' = s := Prod.ext (Fin.ext (by rw [← own_eq s',← own_eq s,p1,p2,same])) (Fin.ext p3)
  have run := did.took
  obtain ⟨_,_,rfl,_⟩ := Shape.arrive (h.mbar (t := s') (.pair 0 (by decide)) (show Fp4.accEmpty + 8 ≤ 228352 by decide) (by decide)) run
  have eve := v.index.own name did.row rfl
  obtain ⟨m',r₂,less',d⟩ := did.before (made_epilogue (win := wins s') low (same ▸ here |> lt.trans)).2.2.2.1 (by earlier)
  obtain ⟨b',_,hb⟩ := d.fence W fun _ => rfl
  have fp : bytes (2 * pair s' + 0) Fp4.accEmpty 8 = bytes t.1 Fp4.accEmpty 8 := by rw [same,Nat.add_zero,even]
  rw [fp] at eve
  have clu := own_clu v h eve evq same
  have moral : G.MorallyStrong e q := by
    refine Exec.MorallyStrong.of_acc eve evq (.inr ⟨?_,?_⟩) <;> simp [Exec.ScopeIncludes,Exec.scope?,Exec.acc?,eve,evq,Op.scope?,Op.mapR,clu]
  exact ⟨m',r₂,b',d,hb,by rw [Exec.tcBeforeFence,hb]; rfl,by rw [Exec.tcAfterFence,hf],e,q,.inr (v.index.part.events.order hb eve (.inl less')),car.observes moral,by rw [Exec.blocks,Exec.acc?,evq]; rfl,
    v.index.part.events.order evq hf (.inl less)⟩

/-- So a multiply's or a copy's work comes to the steps of every later turn. -/
theorem passed_on (W : Whole T) (lead : Lead t (wins t)) (did : Did T t p m r) (before : p < closing i 628) {o : AsyncOp} (hg : G.ev g = .own t (t,m) 0 (.issue o))
    (done : o.committed = true) (ev : G.ev x = .unit g y') (data : G.obj x = false) (cell : ∃ l, G.In x l ∧ G.space l = .tmem)
    (a : Did T t ⟨1,i',1,k',467⟩ n r') (hf : G.ev f = .own t (t,n) 0 (.fence .tcAfter)) (lt : i < i') : G.BaseCause x f := by
  let s : Thread ℓ := (t.1,⟨0,by rw [T.host.threads]; decide⟩)
  have low : kind s < 4 := by rw [lane_zero (t := s) rfl]; decide
  obtain ⟨m₁,r₁,b,d,hb,hop⟩ := given W a hf lead.warp lead.first (s := s) low rfl lt
  obtain ⟨m₂,r₂,less,d₂⟩ := d.before (made_epilogue (win := wins s) low d.inside).2.1 (by earlier)
  obtain ⟨f',_,hf'⟩ := d₂.fence W fun _ => rfl
  exact crossed ((filled W lead did before hg done ev data cell d₂ hf' low rfl).path (tc_path v hf' hb less (.inl rfl) (.inr rfl))) cell hop

/-- The wait of an epilogue lane for its loads. -/
theorem _root_.Lachesis.Fp4.Did.reports (W : Whole T) (a : Did T s p m r) (call : ∀ x, callAt s p x = .tcWait false) : ∃ c, G.ev c = .own s (s,m) 2 (.asyncWait (.tc false)) := by
  obtain ⟨_,rfl,_⟩ := Shape.reported a.clean (call _ ▸ a.took)
  exact (a.own W (k := 2) (j := 0) rfl).imp fun _ => And.right

/-- An epilogue lane's loads up to a turn's second strip come to every step of every later turn. -/
theorem loaded_on (W : Whole T) (low : kind s < 4) (did : Did T s p m r) (before : p < ⟨1,i,1,1,753⟩) (hg : G.ev g = .own s (s,m) 0 (.issue .tcLd))
    (ev : G.ev x = .unit g y') (data : G.obj x = false) (cell : ∃ l, G.In x l ∧ G.space l = .tmem) (warp : kind t = 4) (first : rank t = 0) (same : pair s = pair t)
    (a : Did T t ⟨1,i',1,k',467⟩ n r') (hf : G.ev f = .own t (t,n) 0 (.fence .tcAfter)) (lt : i < i') : G.BaseCause x f := by
  obtain ⟨m₁,r₁,b,d,hb,hop⟩ := given W a hf warp first low same lt
  obtain ⟨m₂,r₂,less,d₂⟩ := d.before (made_epilogue (win := wins s) low d.inside).2.2.1 (by earlier)
  obtain ⟨c,hc⟩ := d₂.reports W fun _ => rfl
  exact crossed ((Exec.ld_reports ⟨by rw [Exec.issueOf,ev],by rw [Exec.asyncOp,hg]⟩ data (v.index.part.events.order hg hc (.inl (did.lt d₂ before))) hc).reach.path
    (Exec.tc_wait_order hc hb (v.index.part.events.order hc hb (.inl less))).base) cell hop

/-! ## To the free -/

/-- **An epilogue lane's loads come to the free of its CTA's cells**, through its last wait, its before-fence and barrier 1. -/
theorem loaded_free (W : Whole T) (low : kind s < 4) (did : Did T s p m r) (part : p.part = 1) (hg : G.ev g = .own s (s,m) 0 (.issue .tcLd))
    (ev : G.ev x = .unit g y') (data : G.obj x = false) (zero : kind t = 0) (cta : s.1.val = t.1.val) (a : Did T t (farewell t 881) n r')
    (hf : G.ev f = .own t (t,n) k' z) (sync : G.allocator f = true) : G.BaseCause x f := by
  have sits {t : Thread ℓ} (low : kind t < 4) : Sits true t := low
  have last (t : Thread ℓ) : visit true t (16 * turns ℓ (pair t)) = farewell t 873 := by simp [visit]
  have uses' (t : Thread ℓ) : 16 * turns ℓ (pair t) < uses true t := by simp [uses]
  have pairs : pair s = pair t := by unfold pair; rw [cta]
  have t0 : kind t < 4 := by omega
  obtain ⟨n',r₁,less,b⟩ := a.before ((visit_iff (by decide : 873 ∈ barLines)).mpr ⟨true,sits t0,_,uses' t,(last t).symm⟩) (by earlier)
  rw [← last t] at b
  obtain ⟨m₁,r₂,e,w,_,_,d,he,hw,te,tw,path⟩ := b.passed W (sits t0) (uses' t) cta (sits low)
  rw [show visit true s (16 * turns ℓ (pair t)) = farewell s 873 by rw [← pairs,last]] at d
  obtain ⟨m₂,r₃,less₂,d₂⟩ := d.before (made_leave (win := wins s) low).2 (by earlier)
  obtain ⟨m₃,r₄,less₃,d₃⟩ := d₂.before (made_leave (win := wins s) low).1 (by earlier)
  obtain ⟨b',_,hb⟩ := d₂.fence W fun _ => rfl
  obtain ⟨c,hc⟩ := d₃.reports W fun _ => rfl
  have first : p < farewell s 869 := by rw [Spot.lt_def]; exact .inl (by rw [part]; exact Nat.lt_succ_self 1)
  have start : G.BasePath c e := (Exec.tc_wait_order hc hb (v.index.part.events.order hc hb (.inl less₃))).base.trans
    (Exec.path_plain (v.index.part.events.order hb he (.inl less₂)) (.inr ⟨_,_,_,hb⟩) te)
  exact ((Exec.ld_reports ⟨by rw [Exec.issueOf,ev],by rw [Exec.asyncOp,hg]⟩ data (v.index.part.events.order hg hc (.inl (did.lt d₃ first))) hc).reach.path
    (start.trans path)).to_allocator (v.index.part.events.order hw hf (.inl less)) (Exec.not_allocator tw) sync

/-- The lead's work of a turn comes to the free of either CTA's cells. -/
theorem filled_free (W : Whole T) (lead : Lead t (wins t)) (did : Did T t p m r) (before : p < closing i 628) (hi : i < turns ℓ (pair t)) {o : AsyncOp}
    (hg : G.ev g = .own t (t,m) 0 (.issue o)) (done : o.committed = true) (ev : G.ev x = .unit g y') (data : G.obj x = false)
    (cell : ∃ l, G.In x l ∧ G.space l = .tmem) (zero : kind s = 0) (same : pair t = pair s) (a : Did T s (farewell s 881) n r')
    (hf : G.ev f = .own s (s,n) k' z) (sync : G.allocator f = true) : G.BaseCause x f := by
  have low : kind s < 4 := by omega
  obtain ⟨m₁,r₁,less,d⟩ := a.before (made_epilogue (win := wins s) low (same ▸ hi)).2.1 (by earlier)
  obtain ⟨f',_,hf'⟩ := d.fence W fun _ => rfl
  exact (filled W lead did before hg done ev data cell d hf' low same).to_allocator (v.index.part.events.order hf' hf (.inl less)) (Exec.allocator_fence hf') sync

end Lachesis.Fp4.Cells
