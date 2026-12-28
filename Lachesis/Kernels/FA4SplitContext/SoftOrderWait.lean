import Kernels.FA4SplitContext.SoftOrderBook

/-! # Transfer waits and before-fences
The loads and the first sixteen stores report through the first release.
The other sixteen stores use a separate wait, fence and warp barrier. -/
namespace Lachesis.FA4SplitContext.Soft.Order.Book
open Front Flow Prepare Tile Exec
open Corr.Fix (Block)
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {B : Block c} {x u j k i m n pc pc' : Nat} {t : S.Thread}
  {A : Book H B x u} {h : Link.Lane x u t} {w : H.E} {D : Transcript}

theorem succeeded {s : State} {env : Env Reg Location} {y : Told}
    (hs : s.pc=pc) (reply : heard pc (fun _ => 0)
      (StepOut.fail ⟨[[meetEv env s full 0 y.ins]],[]⟩)) : MeetOk s y.ins = true := by
  have all := reply _ _ y.ins rfl
  simp only [MeetOk,ArgOk,Offers.all,List.all_eq_true,Bool.and_eq_true]
  intro i _
  simp [all,hs]

private theorem completed {store : Bool}
    (site : A.At h j i (if store then .tcSt else .tcLd) w)
    (wait : (trace p f t B (actual H t B))[atBlock p f t B j + m]? =
      some (tensorWait (S.prog.env t) pc store))
    (fence : (trace p f t B (actual H t B))[atBlock p f t B j + n]? =
      some (fenceAt pc' .tcBefore)) (im : i < m) (mn : m<n) :
    ∃ e, H.X.ev e = .own t (t,(A.script h).pos (atBlock p f t B j+n)) 0
        (.fence .tcBefore) ∧ H.X.ReportedTo w e := by
  let P := A.script h
  obtain ⟨q,iss,edge⟩ := site
  obtain ⟨_,hr,⟨s,y,hs,_,done⟩,reply⟩ := P.visit wait
  rcases done with rfl|⟨rfl,bad⟩
  · obtain ⟨l,load⟩ := (show H.Present t from A.present t) (i:=P.pos (atBlock p f t B j+m))
      (k:=2) (j:=0) (x:=.asyncWait (.tc store)) (by rw [ownAt,hr] <;> rfl)
    obtain ⟨_,hf,sh,_⟩ := P.visit fence
    obtain ⟨e,ev⟩ := (show H.Present t from A.present t) (i:=P.pos (atBlock p f t B j+n))
      (k:=0) (j:=0) (x:=.fence .tcBefore) (by rw [ownAt,hf,sh] <;> rfl)
    exact ⟨e,ev,Issued.wait_before ⟨edge.2,by rw [asyncOp,iss]⟩ edge.1 load ev
      (H.po iss load (.inl (P.strict (Nat.add_lt_add_left im _))))
      (H.po load ev (.inl (P.strict (Nat.add_lt_add_left mn _))))⟩
  cases bad.symm.trans (succeeded hs reply)

theorem load_wait (hj : j<size B) :
    (trace p f t B D)[atBlock p f t B j+7]? =
      some (tensorWait (S.prog.env t) (if j=0 then 2861 else 3198) false) := by
  apply in_turn hj
  cases j <;> rfl

theorem store_wait (hj : j<size B) (hk : k<2) :
    (trace p f t B D)[atBlock p f t B j+(9+4*k)]? =
      some (tensorWait (S.prog.env t) (if j=0 then 2871+13*k else 3208+13*k) true) := by
  apply in_turn hj
  cases j <;> interval_cases k <;> rfl

theorem store_fence (hj : j<size B) (hk : k<2) :
    (trace p f t B D)[atBlock p f t B j+(10+4*k)]? =
      some (fenceAt (if j=0 then 2872+13*k else 3209+13*k) .tcBefore) := by
  apply in_turn hj
  cases j <;> interval_cases k <;> rfl

theorem loaded_before (site : A.At h j (sourceIndex j k) .tcLd w)
    (hj : j<size B) (hk : k<2) :
    ∃ e, H.X.ev e = .own t (t,(A.script h).pos (atBlock p f t B j+10)) 0
        (.fence .tcBefore) ∧ H.X.ReportedTo w e :=
  completed (store:=false) site (load_wait hj) (store_fence hj (k:=0) (by decide))
    (by unfold sourceIndex; split <;> omega) (by decide)

theorem stored_before (site : A.At h j (storeIndex k) .tcSt w)
    (hj : j<size B) (hk : k<2) :
    ∃ e, H.X.ev e = .own t (t,(A.script h).pos (atBlock p f t B j+(10+4*k))) 0
        (.fence .tcBefore) ∧ H.X.ReportedTo w e :=
  completed (store:=true) site (store_wait hj hk) (store_fence hj hk)
    (by unfold storeIndex; omega) (by omega)

end Lachesis.FA4SplitContext.Soft.Order.Book
