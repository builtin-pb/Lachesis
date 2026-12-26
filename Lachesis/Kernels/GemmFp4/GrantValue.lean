import Kernels.GemmFp4.PoolTurn

/-! # At the grant both halves are still in their initial states -/
namespace Lachesis.GemmFp4
open Front Static Warp Exec Stall
set_option maxRecDepth 8000
set_option maxHeartbeats 2500000
variable {ℓ : KLaunch} {E : Type} {X : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {runs : Thread ℓ → List (StepOut Loc)} {e f q : E} {u : Nat} {t : Thread ℓ} {i : Nat}
  (a : ℓ.Admits text.program) (h : Contract ℓ text.program) (hr : (ℓ.prog text.program).Runs runs)
  (hx : (ℓ.prog text.program).Executes runs X) (ad : X.Admitted)
include a h hr hx ad


theorem grant_value (grant : Takes X u e) :
    X.rv e = .tmem [.init,.init] ∧ X.upd? e = some (.alloc 0 16) := by
  obtain ⟨chg,take⟩ := id grant
  obtain ⟨t,m,c,lane,zero,same,slot,op,site⟩ :=
    (Window.full hx).pool_writer h a hr ad chg.real chg.writes chg.mem
  rcases site with ⟨_,_,b,v,ev,fit⟩|⟨pc,rfl|rfl,_,y,ev⟩
  all_goals try solve | simp [upd?,acc?,ev,leaveOp] at take
  have read : X.Reads e := by rw [Reads,acc?,ev]; rfl
  obtain ⟨z,rf⟩ := ad.wf.rf_total _ _ read chg.mem
  obtain ⟨wr,_,here,_⟩ := ad.wf.rf_wf _ _ _ rf
  have ini : X.IsInit z := by
    by_contra bad
    exact grant_minimal a h hr hx ad grant ⟨bad,wr,here⟩ (ad.rmw_source rf chg.writes).1
  have wv := ((Window.full hx).pool_state h a hr ad u).start z ini here
  have rv : X.rv e = X.wv z := by
    have obj := (ad.wf.rv_wf _ read).obj_of rf (by rw [wv]; rfl)
    refine ad.rv_obj read (fun l mem => ?_) obj
    obtain rfl : l = .alloc u 2 := by simpa [Exec.In,fp,ev,Ev.fp] using mem
    exact rf
  have eq : v = .tmem [.init,.init] := by simpa [Exec.rv,acc?,ev,Op.rv?] using rv.trans wv
  have ans := fit (by simpa [Op.answers] using ad.blocks_answers ev rfl)
  rw [eq] at ans
  have lt : b + 16 ≤ allocUnits := by
    simp only [Val.fits,List.all_cons,TmemState.fits,Bool.and_eq_true,decide_eq_true_eq] at ans
    exact ans.1.1.2
  have b0 : b = 0 := by change b + 16 ≤ 16 at lt; omega
  subst b
  exact ⟨rv.trans wv,by rw [upd?,acc?,ev]; rfl⟩

end Lachesis.GemmFp4
