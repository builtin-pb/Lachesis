import Kernels.GemmFp4.Area
import Kernels.GemmFp4.PoolWrite
import Kernels.GemmFp4.LastRound

/-! # The leaders' accesses to the allocator and its handover byte -/
namespace Lachesis.GemmFp4
open Front Static Warp Exec Stall
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

private theorem alone {owner pc : Nat} {ls : List Loc} {o : Op Empty .thread} {l : Loc} {u : Nat}
    (target : l = Loc.hand u ∨ l = .alloc u 2) (mem : l ∈ ls) (own : Own pc owner ls o) :
    ls = [l] ∧ Awaits o ∧ (l = .alloc u 2 → o.obj) := by
  cases own with
  | data soft => rcases target with rfl|rfl <;> exact (soft _ mem).soft.elim
  | word => obtain ⟨_,_,rfl⟩ := mem_bytes.mp mem; rcases target with eq|eq <;> cases eq
  | sync count => cases List.mem_singleton.mp mem; rcases target with rfl|rfl <;> exact count.elim
  | cells cs => obtain ⟨_,_,_,rfl⟩ := cs _ mem; rcases target with eq|eq <;> cases eq
  | hand kind => cases List.mem_singleton.mp mem; exact ⟨rfl,kind,by intro eq; cases eq⟩
  | pool obj kind => cases List.mem_singleton.mp mem; exact ⟨rfl,kind,fun _ => obj⟩

variable {ℓ : KLaunch} {E : Type} {X : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {runs : Thread ℓ → List (StepOut Loc)} {e : E} {l : Loc} {u : Nat}
  (a : ℓ.Admits text.program) (h : Contract ℓ text.program) (hr : (ℓ.prog text.program).Runs runs)
  (hx : (ℓ.prog text.program).Executes runs X) (ad : X.Admitted)

include ad in
theorem wait_valid {t q k s c v ls} (ev : X.ev e = .own t q k (.acc ⟨ls,.read s (.wait c) v⟩)) :
    ∀ x ∈ X.acc? e, x.2.defined := by
  intro x hit
  have ans := ad.waitsSatisfied e x hit
  simp [acc?,ev] at hit
  subst x
  simp [Op.blocks,Op.answers] at ans
  simp [Op.defined,ans]

include a h hr hx ad

theorem managed (target : l = Loc.hand u ∨ l = .alloc u 2) (hi : ¬X.IsInit e)
    (hm : X.IsMemOp e) (here : X.In e l) :
    ∃ (t : Thread ℓ) (m k : Nat) (o : Op Empty .thread), X.ev e = .own t (t,m) k (.acc ⟨[l],o⟩) ∧
      Awaits o ∧ (l = .alloc u 2 → o.obj) := by
  cases ev : X.ev e with
  | init => exact (hi ⟨_,_,ev⟩).elim
  | unit g b =>
    simp only [Exec.In,fp,ev] at here
    rcases unit_kind a h hr hx ad ev with ⟨_,⟨soft,_⟩|⟨cell,_⟩⟩|⟨_,_,eq,_⟩
    · rcases target with rfl|rfl <;> exact (soft _ here).elim
    · obtain ⟨_,_,_,rfl⟩ := cell _ here; rcases target with eq|eq <;> cases eq
    rw [eq] at here
    obtain ⟨_,_,rfl⟩ := mem_bytes.mp here
    rcases target with bad|bad <;> cases bad
  | own t q k x =>
    obtain ⟨nm,_,_,named,_⟩ := id hx
    obtain ⟨m,_,rfl,_⟩ := Prog.own_name named ev
    cases x with
    | acc b =>
      obtain ⟨ls,o⟩ := b
      simp only [Exec.In,fp,ev,Ev.fp] at here
      obtain ⟨eq,kind,obj⟩ := alone target here (owned_event a h hr hx ad ev).choose_spec
      change ls = [l] at eq
      subst ls
      exact ⟨_,_,_,_,rfl,kind,obj⟩
    | _ => simp [IsMemOp,Reads,Writes,acc?,ev] at hm

theorem hand_write (hi : ¬X.IsInit e) (wr : X.Writes e) (mem : X.In e (.hand u)) :
    ∃ (t : Thread ℓ) (m k n : Nat), u = 2 * pair t ∧
      X.ev e = .own t (t,m) k (.acc ⟨[.hand u],.write (.strong .relaxed .cluster) n⟩) := by
  obtain ⟨t,i,r,x,_,g,stage,ev⟩ := (writers h a hr.issued (Window.full hx) ad).pass _ _ wr hi mem
  obtain ⟨b,put,_,_⟩ := g.stages h
  rw [h.even t] at put
  have eq := (List.cons.inj (Option.some.inj (stage.symm.trans put))).1
  subst x
  obtain rfl : u = 2 * pair t := by simpa [Exec.In,fp,ev,Ev.fp] using mem
  exact ⟨_,_,_,_,rfl,ev⟩

theorem hand_event (hi : ¬X.IsInit e) (hm : X.IsMemOp e) (mem : X.In e (.hand u)) :
    ∃ (t : Thread ℓ) (m k : Nat) (o : Op Empty .thread), u = 2 * pair t ∧
      X.ev e = .own t (t,m) k (.acc ⟨[.hand u],o⟩) ∧ X.scope? e = some .cluster ∧
      (∀ v, o ≠ .nc v) ∧ (∀ x ∈ X.acc? e, x.2.defined) := by
  by_cases wr : X.Writes e
  · obtain ⟨t,m,k,n,eq,ev⟩ := hand_write a h hr hx ad hi wr mem
    exact ⟨_,_,_,_,eq,ev,by rw [scope?,acc?,ev]; rfl,by simp,by simp [acc?,ev,Op.defined]⟩
  obtain ⟨t,m,k,o,ev,wait,_⟩ := managed a h hr hx ad (.inl rfl) hi hm mem
  obtain ⟨s,c,v,rfl⟩ := wait (by simpa [Writes,acc?,ev,writes_mapR] using wr)
  obtain ⟨nm,_,_,named,_⟩ := id hx
  obtain ⟨i,j,eq,_,row⟩ := Prog.own_name named ev
  obtain ⟨r,at_,hit⟩ := Option.bind_eq_some_iff.mp row
  obtain ⟨d,slot,op,x,z,mark,pc,run⟩ := (Window.full hx).touched h a hr ad
    ((List.getElem?_eq_some_iff.mp at_).1.le) at_ (Touch.own hit (l := .hand u) (by simp))
  have line : d.spot.pc = 646 := by
    obtain ⟨g',a',b',site⟩ := mark
    have ok : Static.lines (fun p gi => match gi.2 with | .alloc .. => p == 646 | _ => true) 0 text.program.body := by by_reduction
    rw [← pc]
    simpa using Static.lines.get ok site
  have made : Made t (wins ℓ t) d.spot := ⟨_,List.mem_of_getElem? slot,op,rfl⟩
  locate made line with past
  rw [past.1] at run
  have step := (grant_steps h past.2 run (.inr ⟨_,_,_,hit⟩)).2 _ _ _ hit rfl
  rcases step with ⟨_,_,_,bad⟩|⟨_,_,_,bad⟩|⟨_,_,_,_,_,bad⟩|⟨_,cmp,y,good,_⟩
  · cases bad
  · cases bad
  · cases bad
  cases good
  exact ⟨_,_,_,_,rfl,ev,by rw [scope?,acc?,ev]; rfl,by simp,wait_valid ad ev⟩

theorem secure_hand (life : (ℓ.prog text.program).Complete runs →
    ∀ {y}, X.Remote y (.hand u) → X.InLifetime (X.home (.hand u)) y) :
    Secure X (.hand u) ((ℓ.prog text.program).Complete runs) := by
  have num {w} (wr : X.Writes w) (mem : X.In w (.hand u)) : ∃ n, X.wv w = .num n := by
    by_cases hi : X.IsInit w
    · obtain ⟨l,v,ev⟩ := hi
      obtain rfl : l = .hand u := by simpa [Exec.In,fp,ev,eq_comm] using mem
      rw [wv,ev,hx.initial_value ev]
      exact ⟨0,rfl⟩
    obtain ⟨_,_,_,n,_,ev⟩ := hand_write a h hr hx ad hi wr mem
    exact ⟨n,by rw [wv,acc?,ev]; rfl⟩
  refine ⟨?_,?_,?_,?_,?_,life,?_⟩
  · rintro ⟨x,y,wr,mem,ix,iy,ax,ay,_,atom,_⟩
    obtain ⟨t,m,k,o,ht,ex,sx,nx,_⟩ := hand_event a h hr hx ad ix (.inr wr) ax
    obtain ⟨t',m',k',o',ht',ey,sy,ny,_⟩ := hand_event a h hr hx ad iy mem ay
    have group : X.cluOf x = X.cluOf y := by
      obtain ⟨_,_,_,_,_,_,clu,_⟩ := hx.upTo
      rw [cluOf,cluOf,hx.upTo.own_cta ex,hx.upTo.own_cta ey,clu]
      exact h.clu_same (by omega : pair t = pair t')
    exact atom (.inl (MorallyStrong.of_acc ex ey (.inr
      ⟨by simp only [ScopeIncludes,sx]; exact group,by simp only [ScopeIncludes,sy]; exact group.symm⟩) nx ny))
  · intro _ _ rf _
    obtain ⟨wr,_,here,_⟩ := ad.wf.rf_wf _ _ _ rf
    obtain ⟨n,v⟩ := num wr here
    rw [v]
    exact ⟨rfl,fun _ h => by cases h⟩
  · intro x hi hm here _
    obtain ⟨_,_,_,_,_,_,_,_,valid⟩ := hand_event a h hr hx ad hi hm here
    exact valid
  · intro x y co _ obj _ _ mem _
    obtain ⟨_,v⟩ := num (ad.wf.co_wf _ _ co).1 mem
    rw [v] at obj
    cases obj
  · intros
    rw [hx.space]
    exact fun h => Space.noConfusion h
  intro _ _ wr _ here _
  obtain ⟨_,v⟩ := num wr here
  rw [v]
  rfl

theorem secure_pool
    (step : ∀ {w}, ¬X.IsInit w → X.Writes w → X.In w (.alloc u 2) → ∀ x ∈ X.acc? w, x.2.defined)
    (end_ : (ℓ.prog text.program).Complete runs → ∀ {w}, X.Writes w → ¬X.IsInit w →
      X.In w (.alloc u 2) → (∀ b, ¬X.co w b) → (X.wv w).owed = false) :
    Secure X (.alloc u 2) ((ℓ.prog text.program).Complete runs) := by
  have form {e} (hm : X.IsMemOp e) (hi : ¬X.IsInit e) (here : X.In e (.alloc u 2)) :
      X.obj e ∧ X.fp e = [.alloc u 2] := by
    obtain ⟨_,_,_,_,ev,_,obj⟩ := managed a h hr hx ad (.inr rfl) hi hm here
    exact ⟨by simpa [Exec.obj,acc?,ev] using obj rfl,by rw [fp,ev]; rfl⟩
  refine .resource ad (by rw [hx.space]; rfl) ?_ ?_ ?_ end_
  · intro e hm hi here
    have obj := (form hm hi here).1
    exact ⟨obj_reads obj,obj⟩
  · intro x y mx my ix iy ax ay
    obtain ⟨ox,fx⟩ := form mx ix ax
    obtain ⟨oy,fy⟩ := form my iy ay
    exact .inr ⟨ox,oy,fun l => by rw [Exec.In,Exec.In,fx,fy]⟩
  intro e hi hm here
  by_cases wr : X.Writes e
  · exact step hi wr here
  obtain ⟨t,m,k,o,ev,wait,_⟩ := managed a h hr hx ad (.inr rfl) hi hm here
  obtain ⟨s,c,v,rfl⟩ := wait (by simpa [Writes,acc?,ev,writes_mapR] using wr)
  exact wait_valid ad ev

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.secure_hand
#print axioms Lachesis.GemmFp4.secure_pool
