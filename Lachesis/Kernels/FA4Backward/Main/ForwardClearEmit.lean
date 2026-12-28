import Kernels.FA4Backward.Main.ForwardClearSteady

/-! # Final issue, including the one-tile path -/

namespace Lachesis.Backward.Main.Forward
open Front Setup Script Named Load

set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

variable {S : Launches} {D : Setup S} {σ : Stall S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {i j n k m r p c : Nat} {b : Bool}

open Pulse Main.Issuer Main.Bundle

theorem Clock.lastEarly (ctx : Clock σ D pos (8*(i+1)+2)) (h : Active D t)
    (hw : issuing t) (hi : i+1 = work D t) :
    Clear σ D pos t ((mmaBook D t).baseAt (i+1)) (earlyLast D t i) := by
  have lo : i < work D t := by omega
  have mid : ¬i < work D t-1 := by omega
  unfold earlyLast
  refine Tagged.append ?_ reports
  refine Tagged.append ?_ reports
  refine Tagged.append ?_ (Tagged.clear Off.key)
  refine Tagged.append ?_ (Tagged.clear (Off.one .fence))
  refine Tagged.append ?_ (Tagged.one (ctx.gradEmpty h hw hi.le (by omega) ?_))
  refine Tagged.append ?_ (Tagged.one (ctx.ask h hw .qt rfl lo (by simp) (by simp) ?_))
  exact reports
  all_goals
    simp [at88,wait88,Load.Feed.usingTile,Load.Feed.pollAt,Load.Feed.pageStart,Load.Feed.book,hw.2,
      Load.Feed.localWord,Load.Feed.sectionNo,Load.Feed.slot,mid,min_eq_left hi.le]
    <;> omega

theorem Clock.issueTail (ctx : Clock σ D pos (8*(i+1)+4)) (h : Active D t)
    (hw : issuing t) (hi : i+1 = work D t) :
    Clear σ D pos t ((mmaBook D t).baseAt (i+1)) (sentLast D t i) := by
  have lo : i < work D t := by omega
  have mid : ¬i < work D t-1 := by omega
  unfold sentLast
  refine Tagged.append ?_ reports
  refine Tagged.append ?_ reports
  refine Tagged.append ?_ (Tagged.clear Off.dq)
  refine Tagged.append ?_ (Tagged.clear Off.dq)
  refine Tagged.append ?_ (Tagged.clear (Off.one .fence))
  refine Tagged.append ?_ (Tagged.one (ctx.queryEmpty h hw lo (by omega) ?_))
  refine Tagged.append ?_ (Tagged.one (ctx.remoteReady h hw hi.le ?_))
  refine Tagged.append ?_ (Tagged.one (ctx.localReady h hw hi.le ?_))
  exact (ctx.lower (s:=8*(i+1)+2) (by omega)).lastEarly h hw hi
  all_goals
    simp [at96,at352,at152,wait96,wait152,tail96,mid,earlyLast]
    <;> omega

theorem Clock.early (ctx : Clock σ D pos (8*i+2)) (h : Active D t)
    (hw : issuing t) (hi : i ≤ work D t) :
    Clear σ D pos t ((mmaBook D t).baseAt i) (Forward.early D t i) := by
  cases i with
  | zero => exact ctx.initial h hw
  | succ i =>
    rw [Forward.early]
    split
    · exact ctx.steadyEarly h hw (by omega)
    rw [show work D t-1 = i by omega]
    exact ctx.lastEarly h hw (by omega)

theorem Clock.issued (ctx : Clock σ D pos (8*i+4)) (h : Active D t)
    (hw : issuing t) (hi : i ≤ work D t) :
    Clear σ D pos t ((mmaBook D t).baseAt i) (issuedPage D t i) := by
  cases i with
  | zero => exact ctx.warm h hw
  | succ i =>
    change Clear σ D pos t ((mmaBook D t).baseAt (i+1))
      (if i < work D t-1 then Issuer.turn D t i else sentLast D t (work D t-1))
    split
    · exact ctx.middle h hw (by omega)
    rw [show work D t-1 = i by omega]
    exact ctx.issueTail h hw (by omega)

theorem Clock.emit (ctx : Clock σ D pos (8*i+(if b then 2 else 4))) (h : Active D t)
    (hw : issuing t) (hi : i ≤ work D t) :
    Passed σ D pos t (edgeAt (mmaBook D) i (emitEnd D b i) t) := by
  refine cross ctx.before ctx.emb (emit_band D i b)
    (fun {_} _ w => emit_path D w.1 w.2 b)
    (fun {_} hu w _ lt _ s => issuer_start hu w.1.1 ctx.before _ ?_ s.pending)
    ?_ ?_ h ⟨hw,hi⟩
  · change _ < (lead _ _ ++ Issuer.start _).length at lt
    simp only [lead,List.length_append,List.length_cons,List.length_nil] at lt
    exact lt
  · intro u hu w j hj
    have live := hj.trans_le w.2
    have sent_eq : (mmaBook D u).turn j = issuedPage D u j := by
      cases j with
      | zero => rfl
      | succ j => simp only [mmaBook,Book.sandwich,issuedPage,ite_eq_left (show j < work D u-1 by omega)]
    rw [sent_eq]
    exact (ctx.lower (s:=8*j+4) (by split <;> omega)).issued hu w.1 live.le
  intro u hu w
  cases b
  · exact ctx.issued hu w.1 w.2
  exact ctx.early hu w.1 w.2

end Lachesis.Backward.Main.Forward
#print axioms Lachesis.Backward.Main.Forward.Clock.emit
