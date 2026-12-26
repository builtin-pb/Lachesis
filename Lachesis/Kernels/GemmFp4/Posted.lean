import Kernels.GemmFp4.Managed

/-! # The clearing leader has heard the posting leader -/
namespace Lachesis.GemmFp4
open Front Static Warp Exec Stall
set_option maxRecDepth 8000
set_option maxHeartbeats 2500000
variable {ℓ : KLaunch} {E : Type} {X : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {runs : Thread ℓ → List (StepOut Loc)} {e f q : E} {u : Nat} {t : Thread ℓ} {i : Nat}
  (a : ℓ.Admits text.program) (h : Contract ℓ text.program) (hr : (ℓ.prog text.program).Runs runs)
  (hx : (ℓ.prog text.program).Executes runs X) (ad : X.Admitted)
include a h hr hx ad

variable {p : Nat}
omit a h hr ad in
private theorem posted_zero (ini : X.IsInit e) (loc : X.In e (.hand p)) :
    X.fp e = [.hand p] ∧ X.wv e = .num 0 := by
  obtain ⟨l,v,ev⟩ := ini
  obtain rfl : .hand p = l := by simpa [Exec.In,fp,ev] using loc
  rw [Exec.fp,ev,wv,ev,hx.upTo.initial_value ev]
  exact ⟨rfl,rfl⟩

private theorem posted (wr : X.Writes e) (loc : X.In e (.hand p)) (real : ¬X.IsInit e) :
    ∃ (u : Thread ℓ) (m : Nat) (d : Slot) (n : Nat), u.2.val = 0 ∧ p = 2 * pair u ∧
      (tape u (wins ℓ u))[m]? = some d ∧ d.op.isSome ∧ d.spot = grantAt ∧
      X.ev e = .own u (u,m) (if rank u = 1 then 4 else 5)
        (.acc ⟨[.hand p],.write (.strong .relaxed .cluster) n⟩) ∧
      (rank u = 1 → n = 0) ∧ (rank u = 0 → n % 256 = 1) := by
  obtain ⟨t,i,r,x,row,g,stage,ev⟩ := (writers h a hr.issued (Window.full hx) ad).pass _ _ wr real loc
  obtain ⟨b,put,_,fit⟩ := g.stages h
  rw [h.even t] at put
  have eq := (List.cons.inj (Option.some.inj (stage.symm.trans put))).1
  subst x
  obtain rfl : p = 2 * pair t := by simpa [Exec.In,fp,ev,Ev.fp] using loc
  have touch : Touch r (.hand (2 * pair t)) true :=
    Touch.own (k := if rank t = 1 then 4 else 5) (j := 0)
      (b := ⟨[.hand (2 * pair t)],.write (.strong .relaxed .cluster) (if rank t = 1 then 0 else b+1)⟩)
      (by rw [put]; rfl) (by simp)
  obtain ⟨d,slot,op,_,_,mark,pc,_⟩ := (Window.full hx).touched h a hr ad ((Window.full hx).past ev) row touch
  have line : d.spot.pc = 643 := by
    obtain ⟨g',a',b',site⟩ := mark
    have ok : Static.lines (fun p gi => match gi.2 with | .alloc .. => p == 643 | _ => true) 0 text.program.body := by by_reduction
    rw [← pc]
    simpa using Static.lines.get ok site
  obtain ⟨zero,spot⟩ := (steps_iff (by rw [line]; decide)).mp
      (show Made t (wins ℓ t) d.spot from ⟨_,List.mem_of_getElem? slot,op,rfl⟩)
  have head : d.spot = grantAt := by
    rcases spot with e|e|e
    · exact e
    all_goals simp [e,farewell] at line
  have lead := g.lead
  rw [h.leads t zero,decide_eq_true_eq] at lead
  refine ⟨t,i,d,_,lead,rfl,slot,op,head,ev,fun odd => by rw [ite_eq_left odd],?_⟩
  · intro even
    have := fit.resolve_right fun odd => by omega
    unfold unitCols at this
    rw [ite_eq_right (show rank t ≠ 1 by omega)]
    omega
theorem from_leader {v : Val}
    (got : X.ev q = .own t (t,i) 2 (.acc ⟨[.hand (2 * pair t)],.read (.strong .relaxed .cluster)
      (.wait (.cmp .ne 8 false 0 false)) v⟩)) :
    ∃ (u : Thread ℓ) (m : Nat) (d : Slot) (w : E) (n : Nat),
      u.2.val = 0 ∧ pair u = pair t ∧ rank u = 0 ∧ (tape u (wins ℓ u))[m]? = some d ∧ d.op.isSome ∧ d.spot = grantAt ∧
      X.ev w = .own u (u,m) 5 (.acc ⟨[.hand (2 * pair t)],.write (.strong .relaxed .cluster) n⟩) ∧
      X.rf w (.hand (2 * pair t)) q := by
  obtain ⟨x,rfl,ans⟩ : ∃ x, v = .num x ∧ Cmp.on .ne 8 false x 0 = true := by
    have ans := ad.blocks_answers got rfl
    cases v with
    | num x => exact ⟨x,rfl,by simpa [Op.answers,Cond.eval_cmp] using ans⟩
    | _ => simp [Op.answers,Cond.cmp,Cond.eval] at ans
  have nz : x % 256 ≠ 0 := by simp [Cmp.on,Cmp.test] at ans; omega
  have rd : X.Reads q := by rw [Exec.Reads,acc?,got]; rfl
  have fp : X.fp q = [.hand (2 * pair t)] := by rw [Exec.fp,got]; rfl
  have val : X.rv q = .num x := by simp [Exec.rv,acc?,got,Op.mapR,Op.rv?]
  obtain ⟨w,rf⟩ := ad.wf.rf_total q (.hand (2 * pair t)) rd (by simp [Exec.In,fp])
  obtain ⟨wr,_,loc,_⟩ := ad.wf.rf_wf _ _ _ rf
  have diff : ¬(X.fp w = [.hand (2 * pair t)] ∧ X.wv w = .num 0) := by
    rintro ⟨fw,wv⟩
    have ret := ad.wf.rv_wf q rd
    rw [val,fp] at ret
    rcases ret with ⟨obj,_⟩|⟨_,parts⟩
    · cases obj
    have width : (X.space (.hand (2 * pair t))).bits = 8 := by rw [hx.upTo.space]; rfl
    have low := (parts w _ rf).2 0 0 0 rfl (by rw [fw]; rfl) (by rw [wv,width]; rfl)
    rw [width] at low
    exact nz (by simpa [Val.part,bits] using low)
  obtain ⟨u,m,d,n,lane,pair',slot,op,site,post,z,_⟩ := posted a h hr hx ad wr loc (fun ini => diff (posted_zero hx ini loc))
  have even : rank u = 0 := by
    by_contra ne
    have odd : rank u = 1 := by have := rank_lt u; omega
    rw [z odd] at post
    exact diff ⟨by rw [Exec.fp,post]; rfl,by rw [Exec.wv,acc?,post]; rfl⟩
  rw [ite_eq_right (show rank u ≠ 1 by omega)] at post
  exact ⟨u,m,d,w,n,lane,by omega,even,slot,op,site,post,rf⟩


end Lachesis.GemmFp4
