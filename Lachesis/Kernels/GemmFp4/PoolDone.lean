import Kernels.GemmFp4.Balance

/-! # Allocator updates are defined, and the last update leaves both sides empty -/
namespace Lachesis.GemmFp4
open Front Static Warp Exec Stall
set_option maxRecDepth 8000
set_option maxHeartbeats 2500000
variable {ℓ : KLaunch} {E : Type} {X : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {runs : Thread ℓ → List (StepOut Loc)} {e f q : E} {u : Nat} {t : Thread ℓ} {i : Nat}
  (a : ℓ.Admits text.program) (h : Contract ℓ text.program) (hr : (ℓ.prog text.program).Runs runs)
  (hx : (ℓ.prog text.program).Executes runs X) (ad : X.Admitted)
include a h hr hx ad


theorem pool_valid (real : ¬X.IsInit e) (write : X.Writes e) (here : X.In e (.alloc u 2)) :
    ∀ x ∈ X.acc? e, x.2.defined := by
  let pool := (Window.full hx).pool_state h a hr ad u
  obtain ⟨t,r,k,o,b,v,ev,edit⟩ := pool.edits e real write here
  have read : X.Reads e := by rw [Reads,acc?,ev]; rfl
  obtain ⟨z,rf⟩ := ad.wf.rf_total _ _ read here
  obtain ⟨wr,_,mem,_⟩ := ad.wf.rf_wf _ _ _ rf
  obtain ⟨co,near⟩ := ad.rmw_source rf write
  obtain ⟨s,t',val,bal⟩ := pool_balance a h hr hx ad wr mem
  have rv : X.rv e = .tmem [s,t'] := by
    have obj := (ad.wf.rv_wf _ read).obj_of rf (by rw [val]; rfl)
    refine Eq.trans (ad.rv_obj read (fun l mem => ?_) obj) val
    obtain rfl : l = .alloc u 2 := by simpa [Exec.In,fp,ev,Ev.fp] using mem
    exact rf
  have eq : v = .tmem [s,t'] := by simpa [Exec.rv,acc?,ev,Op.rv?] using rv
  subst v
  have up : X.upd? e = some o := by rw [upd?,acc?,ev]; rfl
  intro x act
  simp [acc?,ev] at act
  subst x
  change (o.eval (.tmem [s,t'])).isSome = true
  cases edit with
  | take j =>
    have gv := (grant_value a h hr hx ad (u := u) ⟨⟨real,write,here⟩,j,up⟩).1
    rw [← rv,gv]
    rfl
  | quit j lt => rfl
  | free j lt =>
    have no := released_after a h hr hx ad (u := u) (i := j) ⟨⟨real,write,here⟩,up⟩ co
    rcases bal with ⟨init,_⟩|⟨_,left,right⟩
    · rcases pool_prior a h hr hx ad real write here with ⟨_,bad⟩|⟨g,_,ig,wg,mg,_,pr⟩
      · rw [up] at bad; cases bad
      have start := ad.wf.co_init z g init wg ⟨_,mem,mg⟩ (by rintro rfl; contradiction)
      obtain ⟨_,_,_,_,_,_,eg,edit⟩ := pool.edits g ig wg mg
      exact (near g (.of_obj eg ev (by simp [Op.obj,edit.obj]) rfl) ⟨start,pr⟩).elim
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
    · have held : s.holds 0 16 = true := by rw [TmemState.holds,left.2 no]; rfl
      simp [Upd.eval,held]
    have held : t'.holds 0 16 = true := by rw [TmemState.holds,right.2 no]; rfl
    simp [Upd.eval,held]

theorem free_present (path : ∀ t, (runs t).length = (tape t (wins ℓ t)).length)
    (edit : Change X u e) (small : i < 2) : ∃ f, Frees X u i f := by
  obtain ⟨t,m,c,_,_,same,_⟩ := (Window.full hx).pool_writer h a hr ad edit.real edit.writes edit.mem
  obtain ⟨s,pair',side,lane,zero⟩ := leader h t i small
  obtain ⟨j,d,slot,op,site⟩ := at_tensor (p := farewell s 888) zero (.inr (.inr rfl))
  have lt : j < (runs s).length := by rw [path]; exact (List.getElem?_eq_some_iff.mp slot).1
  obtain ⟨r,x,z,row,ok,took⟩ := (Window.full hx).passed h a hr ad lt le_rfl slot op
  rw [site] at took
  obtain ⟨v,ar⟩ := (leave_stage h zero (.inr rfl) took (.inl ok)).1 lane
  obtain ⟨f,ev⟩ := hx.own_event (t := s) (i := j) (k := 2) (j := 0)
    (x := .acc ⟨[.alloc (2 * pair s) 2],.rmw .weak (leaveOp 888 (rank s)) none v⟩)
    (by rw [ownAt,row]; exact ar)
  rw [pair',same,side] at ev
  exact ⟨f,⟨by simp [IsInit,ev],by rw [Writes,acc?,ev]; rfl,by simp [Exec.In,fp,ev,Ev.fp]⟩,
    by rw [upd?,acc?,ev]; rfl⟩

theorem pool_empty (path : ∀ t, (runs t).length = (tape t (wins ℓ t)).length)
    (wr : X.Writes e) (real : ¬X.IsInit e) (mem : X.In e (.alloc u 2))
    (last : ∀ b, ¬X.co e b) : (X.wv e).owed = false := by
  have released (i : Nat) (small : i < 2) : Released X u i e := by
    obtain ⟨f,free⟩ := free_present a h hr hx ad path (u := u) (e := e) ⟨real,wr,mem⟩ small
    refine ⟨f,free,?_⟩
    by_cases eq : f = e
    · exact .inl eq
    exact .inr ((ad.wf.co_total f e free.1.writes wr ⟨_,free.1.mem,mem⟩ eq).resolve_right (last f))
  obtain ⟨s,t,eq,⟨ini,_⟩|⟨_,left,right⟩⟩ := pool_balance a h hr hx ad wr mem
  · exact (real ini).elim
  rw [eq,Val.owed,List.any_cons,List.any_cons,left.1 (released 0 (by decide)),right.1 (released 1 (by decide))]
  rfl

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.pool_valid
#print axioms Lachesis.GemmFp4.pool_empty
