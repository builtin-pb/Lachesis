import Proofs.Snapshot.Fp8Gemm.Cells.Accesses
import Proofs.Snapshot.Fp8Gemm.Grant.Joined

/-! # The order of a cell's accesses

The grant reaches every multiply, load and free through the barriers that follow the allocation. A visit's multiplies
come to that visit's loads through the commit, and to every later visit and the free through the credits the epilogue
returns. -/
namespace Lachesis.Gemm.Cells
open Front Project Flow Reader Warp Prologue Grant Named

variable {ℓ : KLaunch} {a b c : Nat} {E : Type} {h : Host ℓ program a b c}
  {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {v : View h runs G} {win : Nat → Nat → Fin 32} (F : Full v win) {u : Fin ℓ.nctas} {row : Nat} {t x : Thread ℓ} {i j k : Nat} {e f g : E}

section
set_option maxRecDepth 64000
set_option maxHeartbeats 4000000
theorem after_sync : Interval.check ⟨815,1081,[]⟩ program.body := by by_reduction
theorem after_six : Interval.check ⟨1087,1852,[]⟩ program.body := by by_reduction
theorem quit_test : program.body[1025]? = some (none,.alu (.setp .ne 32 false) 856 [.reg 24,.imm 0]) := by by_reduction
theorem quit_kept : Interval.check ⟨1026,1027,[856]⟩ program.body := by by_reduction
theorem quit_site : program.body[1027]? = some (some (856,true),.bra 1062) := by by_reduction
theorem tail_waits : (List.range 4).all (fun n => program.body[tail n]?.any fun l =>
    match l with | (none,.waitLoop .relaxed .cluster _ _ _ _ [] _ _ _) => true | _ => false) = true := by by_reduction
theorem close_wait : program.body[1071]? = some (none,.waitLoop .acquire .cluster 899 (.disp 896 32 0) .parity (.reg 897) [] 899 false (some (.reg 898))) := by
  by_reduction
theorem close_site : program.body[1078]? = some (none,.arrive (.strong (.relaxed,.relaxed) .cluster) .cluster 903 (.disp 902 32 0) (.imm 1) (.imm 0)) := by
  by_reduction
end

/-- The sites of the pair leader's MMA warp, which waits for the accumulators after its last visit. -/
def leading : Chart := { anywhere with choice := fun p => if p = 1027 then some false else none }

section
set_option maxRecDepth 64000
set_option maxHeartbeats 8000000
theorem tail_paths : (List.range 4).all (fun n => under leading (tail n) 1072) = true := by by_reduction
theorem close_paths : [(1071,1072),(1073,1078),(1072,1073)].all (fun p => under anywhere p.1 p.2) = true := by by_reduction
end

theorem leading_follows (lead : ℓ.clusters.rank t.1 % 2 = 0) : (v.run t).Follows leading := by
  refine ⟨fun k lt g q b site on _ => ?_,fun _ _ => rfl⟩
  simp only [leading] at on
  split at on
  swap; · cases on
  rename_i pc
  cases on
  change program.body[_]? = _ at site
  rw [pc] at site
  cases site.symm.trans quit_site
  have := (v.run t).calculate (xs := [0,0]) (v.start t) rfl lt.le quit_kept quit_test (by omega) (by omega) fun j hj at_ => by
    simp [TState.val,Iterations.Mma.side v (t := t) (k := j) (hj.le.trans lt.le) (by omega) (by omega),lead]
  simp only [Guard.eval,TState.val,this]
  rfl

/-- `f` is the after-fence that an MMA lane passes before it frees. -/
def Last (v : View h runs G) (t : Thread ℓ) (f : E) : Prop :=
  ∃ k, k < (runs t).length ∧ ((v.run t).st k).pc = 1072 ∧ v.name f = .own t k 0 0 ∧ G.ev f = .own t (t,k) 0 (.fence .tcAfter)

include F
theorem Full.whole : Whole v := fun t k _ _ _ _ at_ => F.total _ (by simp [Prog.evAt,at_])
theorem Full.opened : Opened v := Opened.of_valid v fun t _ _ row => F.real t row
omit F

theorem leads_cta (h : Host ℓ program a b c) {w w' : Fin ℓ.nctas} (pa : Paired ℓ u w) (la : ℓ.clusters.rank w % 2 = 0) (pb : Paired ℓ u w')
    (lb : ℓ.clusters.rank w' % 2 = 0) : w = w' := by
  have m := mate_spec h u.isLt
  rcases pa with p|p <;> rcases pb with q|q
  · rw [p,q]
  · rw [p] at la; rw [q] at lb; omega
  · rw [p] at la; rw [q] at lb; omega
  exact Fin.ext (p.trans q.symm)

theorem leads_same (h : Host ℓ program a b c) (a : Leads ℓ u t) (b : Leads ℓ u x) (wa : won win t = true) (wb : won win x = true) : t = x := by
  have cta := leads_cta h a.pair a.lead b.pair b.lead
  simp only [won,beq_iff_eq] at wa wb
  rw [a.warp,cta] at wa
  rw [b.warp] at wb
  have := a.warp
  have := b.warp
  exact Prod.ext cta (Fin.ext (by omega))

/-- Two turns' numbers are one visit's or two visits'. -/
theorem lift_lt {m n : Nat} : ((m : Nat) : WithTop Nat) < ((n : Nat) : WithTop Nat) ↔ m < n := WithTop.coe_lt_coe

include F

/-- The committing lane of a visit is the lane that multiplied, so its commit reports the multiplies. -/
theorem comes_mul {p q : Nat} {y : Access Loc E .unit} (lead : Leads ℓ u t) (yes : won win t = true)
    (mul : Event v t p i k) (small : p < 1013) (issue : Issue v t k q (.mma (128*(i%4)) (256,128)) g) (ev : G.ev e = .unit g y)
    (data : G.obj e = false) (held : ∃ l, G.In e l ∧ G.space l = .tmem) (four : 4 ≤ x.2.val/32) (cta : x.1 = u) (at_ : Fenced v x 1402 i f) : G.BaseCause e f := by
  subst cta
  obtain ⟨m,j,s,g',lead',yes',com,iss,hg,hop⟩ := received F four at_
  obtain rfl := leads_same h lead lead' yes yes'
  have lt := mul.ahead com (multiplier lead.warp) small tails.1
  refine (Exec.CompletedBy.reach (Exec.Issued.reported (i := g) (j := g') ⟨by rw [Exec.issueOf,ev],by rw [Exec.asyncOp,issue.2]⟩ data rfl
    (v.index.part.events.order issue.2 hg (.inl lt)) (by rw [Exec.asyncOp,hg]) iss)).passed held hop

/-- **What an epilogue lane held in a visit has come to the multiplies' fence of any later visit of the same accumulator.** -/
theorem credited {i' : Nat} (lead : Leads ℓ t.1 t) (at_ : Fenced v t 901 i' f) (lt : i < i') (turn : i % 4 = i' % 4)
    (pair : Paired ℓ t.1 x.1) (four : 4 ≤ x.2.val/32) : (∃ f', Fenced v x 1402 i f' ∧ G.Passes f' f) ∧
    ∃ e j, Event v x 1736 i j ∧ G.ev e = .own x (x,j) 2 (.asyncWait (.tc false)) ∧ G.Passes e f := by
  obtain ⟨k,here,_,hf⟩ := at_
  obtain ⟨j,before,back⟩ := here.back F.real (loops (F.present t)) (multiplier lead.warp) (z := 1013) (p := 887)
    (List.all_eq_true.mp paths' (887,1013) (by decide)) (by decide) (by decide) (by decide)
  obtain ⟨q,_,_,_,pos,hq⟩ := back.wait F.total F.real empty_wait
  obtain ⟨n,s,give,name,obs⟩ := F.rings.empty lead back pos lt turn x pair four
  exact returned F four give name obs (by rw [Exec.blocks,Exec.acc?,hq]; rfl) (v.index.part.events.order hq hf (.inl before))
    (after_tcgen05 hf).2

/-- An earlier line that every path crosses, wherever the thread is. -/
theorem earlier {c : Chart} {p q : Nat} (follow : (v.run t).Follows c) (ok : under c p q = true) (lt : p < q) (live : k < (runs t).length)
    (pc : ((v.run t).st k).pc = q) : ∃ j < k, ((v.run t).st j).pc = p := by
  obtain ⟨j,before,en,_⟩ := follow.entered (by rw [v.start]; rfl) (F.real t) ok live
    (by simp only [Region.span,pc]; simp; omega)
  exact ⟨j,before,by simpa [Region.span] using en⟩

/-- The emitted query of a wait loop, wherever the thread is. -/
theorem asked {p d' p' : Nat} {o : Rd} {sc : Scope} {a q : Src Nat} {ph : Phase} {n : Option (Src Nat)} {neg : Bool} (live : k < (runs t).length)
    (pc : ((v.run t).st k).pc = p) (site : program.body[p]? = some (none,.waitLoop o sc d' a ph q [] p' neg n)) :
    ∃ g fp c y, v.name g = .own t k 1 0 ∧ G.ev g = .own t (t,k) 1 (.acc ⟨fp,.read (.strong o sc) (.wait c) y⟩) := by
  have row := List.getElem?_eq_getElem live
  have ok := F.real t row
  obtain ⟨fp,c,y,at_⟩ := waits (Flow.took (by rw [pc]; exact site) rfl ok.fault ok)
  obtain ⟨g,pos,ev⟩ := emitted F.total row (st := 1) (n := 0) (by rw [at_]; rfl)
  exact ⟨g,fp,c,y,pos,ev⟩

theorem fenced {p : Nat} {o : Fence} (live : k < (runs t).length) (pc : ((v.run t).st k).pc = p) (site : program.body[p]? = some (none,.fence o)) :
    ∃ g, v.name g = .own t k 0 0 ∧ G.ev g = .own t (t,k) 0 (.fence o) := by
  have row := List.getElem?_eq_getElem live
  have eq : (runs t)[k]'live = ⟨[[.fence o]],[]⟩ := ((Trace.atFence (v.start t) live.le (by rw [pc]; exact site)).2 row).1
  exact emitted F.total row (by rw [eq]; rfl)

omit F in
/-- A pair lies in one cluster. -/
theorem together (h : Host ℓ program a b c) {u w : Fin ℓ.nctas} (pair : Paired ℓ u w) : ℓ.clusters.clu w = ℓ.clusters.clu u := by
  rcases pair with e|e
  · rw [e]
  have hr := h.rank_lt u
  rw [e]
  exact (h.member u.isLt (Nat.xor_lt_two_pow (show _ < 2^2 from hr) (by decide))).2.2

/-- A visit that any thread of the cluster has begun is one of those a finished MMA lane has made. -/
theorem bounded {d : Client} {p : Nat} (warp : t.2.val/32 = 0) (at_ : Last v t f) (held : Event v x p i j) (role' : View.assigned x d)
    (cluster : ℓ.clusters.clu x.1 = ℓ.clusters.clu t.1) : i ≤ (v.book t).last := by
  obtain ⟨k,live,pc,_,hf⟩ := at_
  have role := multiplier warp
  have ne : ((runs t)[k]'live) ≠ ⟨[],[]⟩ := by
    have := ((Trace.atFence (v.start t) live.le (by rw [pc]; exact end_after)).2 (List.getElem?_eq_getElem live)).1
    rw [this]; simp
  have pos : v.entry t ≤ k := by
    obtain ⟨_,s⟩ := (v.log t).chose
    exact (s.range (by omega) (by omega) (List.getElem?_eq_getElem live) ne).1
  have done := v.finished role pos live.le (by rw [pc]; decide)
  exact v.among F.sch F.total (u := t.1) rfl cluster role role' (done.trans live.le) held.visit held.live.le

/-- **What an epilogue lane held in any visit has come to the leader's last fence.** -/
theorem settled_up (lead : Leads ℓ t.1 t) (at_ : Last v t f) (bound : i ≤ (v.book t).last) (pair : Paired ℓ t.1 x.1)
    (four : 4 ≤ x.2.val/32) : (∃ f', Fenced v x 1402 i f' ∧ G.Passes f' f) ∧
    ∃ e j, Event v x 1736 i j ∧ G.ev e = .own x (x,j) 2 (.asyncWait (.tc false)) ∧ G.Passes e f := by
  obtain ⟨k,live,pc,_,hf⟩ := at_
  obtain ⟨n,small,turn⟩ : ∃ n < 4, i % 4 = ((v.book t).last+1+n) % 4 := ⟨(i + 4 - ((v.book t).last+1) % 4) % 4,Nat.mod_lt _ (by decide),by omega⟩
  obtain ⟨m,before,at'⟩ := earlier F (leading_follows (v := v) lead.lead) (List.all_eq_true.mp tail_paths n (List.mem_range.mpr small))
    (by unfold tail; omega) live pc
  have site := List.all_eq_true.mp tail_waits n (List.mem_range.mpr small)
  obtain ⟨l,hl,form⟩ := (Option.any_eq_true _ _).mp site
  split at form <;> try contradiction
  obtain ⟨q,_,_,_,name,hq⟩ := asked F (before.trans live) at' hl
  obtain ⟨z,s,give,name',obs⟩ := F.rings.drained lead (before.trans live) small at' name bound turn x pair four
  exact returned F four give name' obs (by rw [Exec.blocks,Exec.acc?,hq]; rfl) (v.index.part.events.order hq hf (.inl before))
    (after_tcgen05 hf).2

/-- **The follower's last fence follows the leader's.** -/
theorem crossed (warp : t.2.val/32 = 0) (odd : ℓ.clusters.rank t.1 % 2 = 1) (at_ : Last v t f) (other : x.1.val = mate ℓ t.1) (warp' : x.2.val/32 = 0) :
    ∃ f', Last v x f' ∧ G.Passes f' f := by
  obtain ⟨k,live,pc,_,hf⟩ := at_
  obtain ⟨m,before,at'⟩ := earlier F (follows (v := v) t) (List.all_eq_true.mp close_paths (1071,1072) (by decide)) (by decide) live pc
  obtain ⟨q,_,_,_,name,hq⟩ := asked F (before.trans live) at' close_wait
  obtain ⟨j,s,lj,pj,name',obs⟩ := F.rings.close warp (before.trans live) at' name x other warp'
  have even : ℓ.clusters.rank x.1 % 2 = 0 := by rw [other,(mate_spec h t.1.isLt).2.2.2,odd]
  rw [ite_eq_left even] at pj
  have ok := F.real x (List.getElem?_eq_getElem lj)
  obtain ⟨u,hs⟩ : ∃ u, G.ev s = .own x (x,j) 0 (.acc u) := by
    obtain ⟨⟨y,w⟩,step⟩ := Flow.took (by rw [pj]; exact close_site) rfl ok.fault ok
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
    obtain ⟨_,_,_,_,_,_,_,_,_,_,eq,_⟩ := step
    exact ⟨_,v.index.own name' (List.getElem?_eq_getElem lj) (by rw [← eq]; rfl)⟩
  obtain ⟨j2,l2,p2⟩ := earlier F (follows (v := v) x) (List.all_eq_true.mp close_paths (1073,1078) (by decide)) (by decide) lj pj
  obtain ⟨b',_,hb⟩ := fenced F (l2.trans lj) p2 end_before
  obtain ⟨j1,l1,p1⟩ := earlier F (follows (v := v) x) (List.all_eq_true.mp close_paths (1072,1073) (by decide)) (by decide) (l2.trans lj) p2
  obtain ⟨f',n',h'⟩ := fenced F (l1.trans (l2.trans lj)) p1 end_after
  refine ⟨f',⟨j1,l1.trans (l2.trans lj),p1,n',h'⟩,b',.single (Exec.CausalPo.base (.of (v.index.part.events.order h' hb (.inl l1))
    (.inl (by rw [(after_tcgen05 h').1,Exec.tcgen05,hb])) (Exec.allocator_fence h'))),by simp [Exec.tcBeforeFence,hb],(after_tcgen05 hf).2,s,q,.inr (v.index.part.events.order hb hs (.inl l2)),obs,
    by rw [Exec.blocks,Exec.acc?,hq]; rfl,v.index.part.events.order hq hf (.inl before)⟩

/-! ## The accesses -/

omit F in
/-- An epilogue lane of a CTA. -/
def drainer (h : Host ℓ program a b c) (u : Fin ℓ.nctas) : Thread ℓ := (u,⟨128,by rw [Scheduler.threads h]; decide⟩)

omit F in
theorem drainer_four : 4 ≤ (drainer h u).2.val/32 := by simp [drainer]

omit F in
/-- The performing lane of the pair's leader. -/
theorem leader (h : Host ℓ program a b c) (u : Fin ℓ.nctas) : ∃ t : Thread ℓ, Leads ℓ u t ∧ t.2.val = 0 := by
  obtain ⟨small,_,_,parity⟩ := mate_spec h u.isLt
  by_cases even : ℓ.clusters.rank u % 2 = 0
  · exact ⟨allocator h u,⟨.inl rfl,even,by simp [allocator]⟩,rfl⟩
  exact ⟨allocator h ⟨mate ℓ u,small⟩,⟨.inr rfl,by change ℓ.clusters.rank (mate ℓ u) % 2 = 0; omega,by simp [allocator]⟩,rfl⟩

omit F in
theorem Leads.self (l : Leads ℓ u t) : Leads ℓ t.1 t := ⟨.inl rfl,l.lead,l.warp⟩

omit F in
theorem Paired.symm (h : Host ℓ program a b c) {u w : Fin ℓ.nctas} (p : Paired ℓ u w) : Paired ℓ w u := by
  rcases p with e|e
  · exact .inl e.symm
  exact .inr (by rw [e]; exact (mate_spec h u.isLt).2.2.1.symm)

/-- **What came to the leader's last fence has come to the last fence of each CTA's performing lane.** -/
theorem finish (zero : t.2.val = 0) (at_ : Last v t f) : ∃ t' f', Leads ℓ t.1 t' ∧ Last v t' f' ∧ (f' = f ∨ G.Passes f' f) := by
  by_cases even : ℓ.clusters.rank t.1 % 2 = 0
  · exact ⟨t,f,⟨.inl rfl,even,by omega⟩,at_,.inl rfl⟩
  obtain ⟨t',lead,zero'⟩ := leader h t.1
  have other : t'.1.val = mate ℓ t.1 := by
    rcases lead.pair with e|e
    · have := lead.lead; rw [e] at this; omega
    exact e
  obtain ⟨f',last,hop⟩ := crossed F (x := t') (by omega) (by omega) at_ other lead.warp
  exact ⟨t',f',lead,last,.inr hop⟩

variable {l : Loc}

omit F in
/-- The wait after a visit's loads completes each of them. -/
theorem load_done {p : Nat} {y : Val} {l' : Loc} {e' : E} (four : 4 ≤ x.2.val/32) (at_ : Event v x p i k) (small : p < 1736)
    (issue : Issue v x k 0 .tcLd g) (ev : G.ev e = .unit g ⟨[l'],.read .weak (.feed .tmem) y⟩) (wait : Event v x 1736 i j)
    (hw : G.ev e' = .own x (x,j) 2 (.asyncWait (.tc false))) : G.CompletedBy e e' :=
  Exec.ld_reports ⟨by rw [Exec.issueOf,ev],by rw [Exec.asyncOp,issue.2]⟩ (by rw [Exec.obj,Exec.acc?,ev]; rfl)
    (v.index.part.events.order issue.2 hw (.inl (at_.ahead wait (epilogue h four) small tails.2))) hw

/-- The grant reaches the fences before the multiplies and the loads. -/
theorem granted_mul {y : Val} (zero : t.2.val = 0) (even : ℓ.clusters.rank t.1 % 2 = 0) (live : k < (runs t).length) (pc : ((v.run t).st k).pc = 813)
    (hg : G.ev g = .own t (t,k) 4 (.acc ⟨cells t.1 ++ cells (mate ℓ t.1),.rmw .weak (.alloc 0 16) none y⟩))
    (same : x.1 = t.1) (warp : x.2.val/32 = 0) (at_ : Fenced v x 901 i f) : G.BaseCause g f := by
  obtain ⟨j,here,_,hf⟩ := at_
  obtain ⟨n,lt,site,_,_⟩ := Interval.source (v.run x) after_sync (by rw [v.start]; rfl) here.live.le (by rw [here.line]; decide) (by rw [here.line]; decide)
  have row := List.getElem?_eq_getElem (lt.trans here.live)
  have good := F.real x row
  have line : program.body[((v.run x).st n).pc]? = some (none,.barWarp (.imm full)) := by rw [site]; exact Iterations.Mma.syncWarp
  obtain ⟨mt,eq,_⟩ := Rejoin.record (Flow.took line rfl good.fault good) (.inr ((F.real x).clean _ (by have := here.live; omega)))
  obtain ⟨z,pos,hz⟩ := emitted F.total row (st := 1) (n := 0) (by rw [eq]; rfl)
  obtain ⟨n',y',_,pc',live',_,hy,path⟩ := Rejoin.seen v.run v.index v.issued v.met v.admitted
    (by rw [Scheduler.threads h]) (s := t) same.symm (by omega) line pos
  refine (joined v (Full.whole F) (Full.opened F) zero zero even (.inl rfl) pc live hg (by decide) hy live' (by omega) (by omega)).path (path.trans ?_)
  exact Exec.CausalPo.base (.of (v.index.part.events.order hz hf (.inl lt)) (.inr (.inr (.inl (after_tcgen05 hf).2))) (Exec.allocator_read hz))

theorem granted_load {y : Val} (zero : t.2.val = 0) (even : ℓ.clusters.rank t.1 % 2 = 0) (live : k < (runs t).length) (pc : ((v.run t).st k).pc = 813)
    (hg : G.ev g = .own t (t,k) 4 (.acc ⟨cells t.1 ++ cells (mate ℓ t.1),.rmw .weak (.alloc 0 16) none y⟩))
    (pair : Paired ℓ t.1 x.1) (at_ : Fenced v x 1402 i f) : G.BaseCause g f := by
  obtain ⟨j,here,_,hf⟩ := at_
  obtain ⟨n,lt,site,_,_⟩ := Interval.source (v.run x) after_six (by rw [v.start]; rfl) here.live.le (by rw [here.line]; decide) (by rw [here.line]; decide)
  have row := List.getElem?_eq_getElem (lt.trans here.live)
  have good := F.real x row
  have wait := waited_six v row site good ((F.real x).clean _ (by have := here.live; omega))
  have C : Crew runs x.1 (Crews.name true) (Crews.seats x.1 true) 160 := Crews.crew v x.1 true
  obtain ⟨r',u',row',shape⟩ := C.arrive (C.only wait)
  cases row.symm.trans row'
  obtain ⟨z,hz⟩ := C.wait wait row shape
  obtain ⟨w,pos,hw⟩ := emitted F.total row (st := 3) (n := 0) (by rw [hz]; rfl)
  obtain ⟨a',i',hit,_,posA,path⟩ := passes v.index C v.admitted
    (fun s hs => congrArg _ (Crews.mem_seats.mp hs).1) (t := allocator h x.1)
    (Crews.mem_seats.mpr ⟨rfl,by simp [Crews.uses,allocator]⟩) wait rfl pos
  obtain ⟨u'',ha⟩ := arrived v.index C hit posA
  obtain ⟨r'',row'',touch⟩ := hit
  have at6 : ((v.run (allocator h x.1)).st i').pc = 817 := by
    obtain ⟨_,_,mem,_,_,_,rfl,_⟩ := Crews.touched v row'' touch
    rcases Crews.role v row'' (by simp [syncEvs]) mem with ⟨z,_⟩|⟨_,bad⟩
    · exact z
    simp [allocator] at bad
  refine (joined v (Full.whole F) (Full.opened F) (t' := allocator h x.1) zero rfl even pair pc live hg (by decide) ha
    (List.getElem?_eq_some_iff.mp row'').1 (by omega) (by omega)).path (path.trans ?_)
  exact Exec.CausalPo.base (.of (v.index.part.events.order hw hf (.inl lt)) (.inr (.inr (.inl (after_tcgen05 hf).2))) (Exec.allocator_read hw))

end Lachesis.Gemm.Cells
