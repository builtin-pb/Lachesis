import Kernels.GemmFp4.BarIndex

/-! # Every access to a CTA barrier is from a visit -/
namespace Lachesis.GemmFp4
open Front Static Warp Exec
open Flow (State Took)
set_option maxHeartbeats 2400000
set_option maxRecDepth 30000

variable {ℓ : KLaunch} {t : Thread ℓ} {one : Bool} {c i j k m n u : Nat} {s z : State} {r : StepOut Loc}
  {E : Type} {X : Exec (ids (Thread ℓ) Nat Nat Loc) E} {stop : Thread ℓ → Nat}
  {runs : Thread ℓ → List (StepOut Loc)}
local notation "Eₜ" => Prog.env (ℓ.prog text.program) t

private theorem only_bar (h : Contract ℓ text.program) {id target : BarId}
    (valid : id = 2 ∧ n = 160 ∨ id = 1 ∧ n = 128)
    (v : Took Eₜ s (.bar (.imm id.val) (.imm n) .sync) r z) :
    r.unit = [] ∧ ∀ k j (b : Access Loc Empty .thread), (r.own[k]?).bind (·[j]?) = some (.acc b) →
      Loc.bar u target ∈ b.fp → t.1.val = u ∧ id = target ∧ j = 0 ∧
        b.fp = [.bar u target] ∧ b.op.obj ∧ b.op.reads ∧ (b.op.writes = false → ∃ p y, b.op = .read (.strong .acquire .cta) (.wait (.past p)) y) ∧ (b.op.writes → k = 2 ∧ ∃ y,
          b.op = .rmw (.strong (.relaxed,.release) .cta) (.bar (n,none) 0 n 1) none y) := by
  obtain ⟨told,⟨eq,unit⟩|⟨eq,_,unit⟩⟩ := Stall.barrier_form h valid v <;> refine ⟨unit,?_⟩
  all_goals
    intro k j b hit
    rcases k with _|_|_|_|k <;> rcases j with _|_|j <;>
      simp [eq,syncEvs,barEvs,meetEv,env_bar,env_meet] at hit
    all_goals subst b; simp [Op.writes,Op.reads,Op.obj,Upd.obj,Cond.obj,eq_comm]
  all_goals exact fun l e => ⟨l,e,l,e⟩

variable (h : Contract ℓ text.program) (a : ℓ.Admits text.program) (hr : (ℓ.prog text.program).Runs runs)
  (hx : Window ℓ text.program runs X stop) (ad : X.Admitted)
include h a hr hx ad

private theorem visit_touch {wr : Bool} {target : BarId} (le : i ≤ stop t) (row : (runs t)[i]? = some r)
    (touch : Touch r (.bar u target) wr) :
    r.unit = [] ∧ ∀ k j (b : Access Loc Empty .thread), (r.own[k]?).bind (·[j]?) = some (.acc b) →
      Loc.bar u target ∈ b.fp → t.1.val = u ∧ j = 0 ∧ ∃ one, target = barId one ∧ b.fp = [.bar u target] ∧ b.op.obj ∧ b.op.reads ∧
        (b.op.writes = false → ∃ p y, b.op = .read (.strong .acquire .cta) (.wait (.past p)) y) ∧
        (b.op.writes → k = 2 ∧ (∃ y, b.op = .rmw (.strong (.relaxed,.release) .cta)
          (.bar (quota one,none) 0 (quota one) 1) none y) ∧ ∃ n, Visit one t n i) := by
  obtain ⟨d,hit,op,s,z,marked,pc,took⟩ := hx.touched h a hr ad le row touch
  obtain ⟨g,b,n,f,line⟩ := marked
  have sites : Static.lines (fun p gi => match gi.2 with
    | .bar .. => Stall.barLines.contains p
    | _ => true) 0 text.program.body = true := by by_reduction
  have where_ : d.spot.pc ∈ Stall.barLines := by
    rw [← pc]
    simpa only [Nat.zero_add,List.contains_iff_mem] using Static.lines.get sites line
  obtain ⟨w,sits,n,lt,spot⟩ := (visit_iff where_).mp (show Made t (wins ℓ t) d.spot from
    ⟨_,List.mem_of_getElem? hit,op,rfl⟩)
  rw [spot,visit_call w n _ sits] at took
  obtain ⟨unit,own⟩ := only_bar (u := u) (target := target) h (bar_kind w) took
  refine ⟨unit,fun k j b hb hl => ?_⟩
  obtain ⟨block,id,rfl,fp,obj,rd,wt,wr⟩ := own k j b hb hl
  exact ⟨block,rfl,w,id.symm,fp,obj,rd,wt,fun write => ⟨(wr write).1,(wr write).2,n,sits,lt,d,hit,op,spot⟩⟩

theorem Window.bar_event {e : E} {target : BarId} (real : ¬X.IsInit e) (access : X.Reads e ∨ X.Writes e) (loc : X.In e (.bar u target)) :
    ∃ one, target = barId one ∧ (∃ (t : Thread ℓ) (q : Thread ℓ × Nat) (k : Nat) (op : Op Empty .thread), X.ev e = .own t q k (.acc ⟨[.bar u target],op⟩) ∧ op.obj = true ∧ op.reads ∧ (op.writes = false → ∃ p y, op = .read (.strong .acquire .cta) (.wait (.past p)) y)) ∧
      (X.Writes e → (bars X u).Arr one e) := by
  obtain ⟨name,_,_,ev,_⟩ := hx.events
  cases he : X.ev e with
  | init => exact (real ⟨_,_,he⟩).elim
  | unit =>
    obtain ⟨t,k,w,j,r,b0,_,read,hit,index,hb⟩ := Prog.unit_name ev he
    simp only [Access.mk.injEq] at hb
    simp only [Exec.In,Exec.fp,he] at loc
    rw [hb.1] at loc
    obtain ⟨us,hu,hj⟩ := Option.bind_eq_some_iff.mp hit
    have unit := (visit_touch (target := target) (u := u) h a hr hx ad (hx.unit ev index) read
      (wr := b0.op.writes) (.inr ⟨us,List.mem_of_getElem? hu,b0,List.mem_of_getElem? hj,loc,rfl⟩)).1
    simp [unit] at hu
  | own t q k x =>
    obtain ⟨i,j,rfl,_,at_⟩ := Prog.own_name ev he
    cases x with
    | acc b =>
      simp only [Exec.In,Exec.fp,he,Ev.fp] at loc
      obtain ⟨r,row,hit⟩ := Option.bind_eq_some_iff.mp at_
      obtain ⟨block,_,w,rfl,fp,obj,rd,wt,wr⟩ := (visit_touch (target := target) (u := u) h a hr hx ad
        (hx.past he) row (Touch.own hit loc)).2 _ _ _ hit loc
      refine ⟨w,rfl,⟨t,_,k,b.op,by cases b; simp only at fp; subst_vars; rfl,obj,rd,wt⟩,fun writes => ?_⟩
      simp only [Exec.Writes,Exec.acc?,he,Option.any_some,writes_mapR] at writes
      obtain ⟨rfl,⟨x,bop⟩,n,v⟩ := wr writes
      refine ⟨n,t.2.val,t,i,x,block,rfl,v,?_⟩
      rw [he]
      cases b
      simp only at fp bop
      subst_vars
      rfl
    | _ => simp [Exec.Reads,Exec.Writes,acc?,he] at access

theorem Window.bar_unique {p : Nat}
    {x y : E} (first : (bars X u).arr one n p x) (second : (bars X u).arr one n p y) : x = y := by
  obtain ⟨name,inj,_,ev,_⟩ := hx.events
  have at_ {e : E} {t : Thread ℓ} {i : Nat} {v : Val}
      (he : X.ev e = .own t (t,i) 2 (.acc ⟨[.bar u (barId one)],.rmw (.strong (.relaxed,.release) .cta)
        (.bar (quota one,none) 0 (quota one) 1) none v⟩)) : name e = .own t i 2 0 := by
    obtain ⟨m,j,eq,nm,at_⟩ := Prog.own_name ev he
    cases eq
    obtain ⟨r,row,hit⟩ := Option.bind_eq_some_iff.mp at_
    have idx := (visit_touch (target := barId one) (u := u) h a hr hx ad (hx.past he)
      row (Touch.own hit List.mem_cons_self)).2 _ _ _ hit List.mem_cons_self
    rw [nm,idx.2.1]
  obtain ⟨t,i,v,cta,tid,seen,ev⟩ := first
  obtain ⟨t',i',v',cta',tid',seen',ev'⟩ := second
  obtain rfl : t = t' := Prod.ext (Fin.ext (cta.trans cta'.symm)) (Fin.ext (tid.trans tid'.symm))
  obtain rfl := (seen.same seen').mpr rfl
  exact inj ((at_ ev).trans (at_ ev').symm)

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.Window.bar_event
