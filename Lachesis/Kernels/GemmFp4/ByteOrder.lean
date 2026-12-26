import Kernels.GemmFp4.ByteWrite

/-! # The odd block reads the even block's byte before clearing it -/
namespace Lachesis.GemmFp4.Stall
open Front Static Warp Exec
open Flow (State Took)
set_option maxRecDepth 30000
set_option maxHeartbeats 2500000

variable {ℓ : KLaunch} {t u : Thread ℓ} {C : Stall ℓ} {c d : Slot} {i j k m n p : Nat}
  {e f q : {x // C.D x}} (a : ℓ.Admits text.program) (h : Contract ℓ text.program)

include a h

theorem hand_source {v : Val}
    (got : C.H.ev q = .own t (t,i) 2 (.acc ⟨[.hand (2 * pair t)],.read (.strong .relaxed .cluster)
      (.wait (.cmp .ne 8 false 0 false)) v⟩)) :
    ∃ (u : Thread ℓ) (m : Nat) (d : Slot) (w : {x // C.D x}) (n : Nat),
      u.2.val = 0 ∧ pair u = pair t ∧ rank u = 0 ∧ (tape u (wins ℓ u))[m]? = some d ∧ d.spot = grantAt ∧
      C.H.ev w = .own u (u,m) 5 (.acc ⟨[.hand (2 * pair t)],.write (.strong .relaxed .cluster) n⟩) ∧
      C.H.rf w (.hand (2 * pair t)) q := by
  obtain ⟨x,rfl,ans⟩ : ∃ x, v = .num x ∧ Cmp.on .ne 8 false x 0 = true := by
    have ans := C.admitted.blocks_answers got rfl
    cases v with
    | num x => exact ⟨x,rfl,by simpa [Op.answers,Cond.eval_cmp] using ans⟩
    | _ => simp [Op.answers,Cond.cmp,Cond.eval] at ans
  have nz : x % 256 ≠ 0 := by simp [Cmp.on,Cmp.test] at ans; omega
  have rd : C.H.Reads q := by rw [Exec.Reads,acc?,got]; rfl
  have fp : C.H.fp q = [.hand (2 * pair t)] := by rw [Exec.fp,got]; rfl
  have val : C.H.rv q = .num x := by simp [Exec.rv,acc?,got,Op.mapR,Op.rv?]
  obtain ⟨w,rf⟩ := C.admitted.wf.rf_total q (.hand (2 * pair t)) rd (by simp [Exec.In,fp])
  obtain ⟨wr,_,loc,_⟩ := C.admitted.wf.rf_wf _ _ _ rf
  have diff : ¬(C.H.fp w = [.hand (2 * pair t)] ∧ C.H.wv w = .num 0) := by
    rintro ⟨fw,wv⟩
    have ret := C.admitted.wf.rv_wf q rd
    rw [val,fp] at ret
    rcases ret with ⟨obj,_⟩|⟨_,parts⟩
    · cases obj
    have width : (C.H.space (.hand (2 * pair t))).bits = 8 := by rw [C.window.events.space]; rfl
    have low := (parts w _ rf).2 0 0 0 rfl (by rw [fw]; rfl) (by rw [wv,width]; rfl)
    rw [width] at low
    exact nz (by simpa [Val.part,bits] using low)
  obtain ⟨u,m,d,n,lane,pair',slot,site,post,z,_⟩ := byte_write a h wr loc (fun ini => diff (byte_zero ini loc))
  have even : rank u = 0 := by
    by_contra ne
    have odd : rank u = 1 := by have := rank_lt u; omega
    rw [z odd] at post
    exact diff ⟨by rw [Exec.fp,post]; rfl,by rw [Exec.wv,acc?,post]; rfl⟩
  rw [ite_eq_right (show rank u ≠ 1 by omega)] at post
  exact ⟨u,m,d,w,n,lane,by omega,even,slot,site,post,rf⟩

theorem clear_later (same : pair u = pair t) (lead : u.2.val = 0) (even : rank u = 0)
    (slot : (tape u (wins ℓ u))[m]? = some d) (spot : d.spot = grantAt)
    (post : C.H.ev e = .own u (u,m) 5 (.acc ⟨[.hand (2 * pair t)],.write (.strong .relaxed .cluster) n⟩))
    (clear : C.H.ev f = .own t (t,i) 4 (.acc ⟨[.hand (2 * pair t)],.write (.strong .relaxed .cluster) p⟩))
    (unique : ∀ f n', C.H.ev f = .own u (u,m) 5 (.acc ⟨[.hand (2 * pair t)],.write (.strong .relaxed .cluster) n'⟩) → e = f)
    {v : Val} (got : C.H.ev q = .own t (t,i) 2 (.acc ⟨[.hand (2 * pair t)],.read (.strong .relaxed .cluster)
      (.wait (.cmp .ne 8 false 0 false)) v⟩)) : C.H.co e f := by
  obtain ⟨u',m',d',w,n',lead',same',even',slot',spot',post',rf⟩ := hand_source a h got
  obtain rfl := same_leader lead lead' (even.trans even'.symm) (same.trans same'.symm)
  obtain rfl := (sorted_index (tape_sorted _ _) slot slot').2.mp (spot.trans spot'.symm)
  obtain rfl := unique w n' post'
  obtain ⟨_,_,_,_,_,_,clu,_⟩ := C.window.events
  have group : C.H.cluOf e = C.H.cluOf q := by
    rw [cluOf,cluOf,C.window.events.own_cta post,C.window.events.own_cta got,clu]
    change ℓ.clusters.cta u.1 0 = ℓ.clusters.cta t.1 0
    rw [h.cta_eq,h.cta_eq,same]
  have strong : C.H.MorallyStrong e q := .of_acc post got (.inr
    ⟨by simp [ScopeIncludes,scope?,acc?,post,Op.scope?,group],by simp [ScopeIncludes,scope?,acc?,got,Op.scope?,group]⟩)
  have path : C.H.BasePath q f := (CausalPo.ordinary (C.window.events.order got clear (.inr ⟨rfl,by decide⟩))
    (by simp [tcgen05,got]) (by simp [tcgen05,clear])).base
  have pp := path.reach.one_proxy (C.admitted.base_ne path) (by rw [proxy_own got,proxy_own clear]) (.inl (proxy_own got))
  obtain ⟨wr,_,loc,_⟩ := C.admitted.wf.rf_wf _ _ _ rf
  exact C.admitted.co_of_cause wr (by rw [Exec.Writes,acc?,clear]; rfl) ⟨_,loc,by simp [Exec.In,Exec.fp,clear,Ev.fp]⟩
    (by rintro rfl; rw [post] at clear; simp at clear) (.inr (.inl ⟨q,.inl (.single ⟨.of_lone rf (by simp [Exec.In,Exec.fp,got,Ev.fp]),strong⟩),pp⟩))

end Lachesis.GemmFp4.Stall
#print axioms Lachesis.GemmFp4.Stall.clear_later
