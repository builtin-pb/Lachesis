import Kernels.FA4Backward.Main.ForwardSettled
import Kernels.FA4Backward.Main.ComputeValuePages
import Kernels.FA4Backward.Main.PulseTagged

/-! # Terminal page credits

At +328 the loader has issued the final Qᵗ and observed both last
tensor fills. The final +152 protects the last pair of dQ issues.
There is no subsequent phase with which it could be confused. -/

namespace Lachesis.Backward.Main.Forward
open Front Setup Script Named Load

set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

variable {S : Launches} {D : Setup S} {σ : Stall S} {t : S.Thread}
  {pos : S.Thread → Nat → Nat} {i j : Nat}

theorem Clock.woke (ctx : Clock σ D pos (8*work D t)) (h : Active D t) :
    (plan D σ.H pos).Full Word.mode (.mb (block t) 328) 0 := by
  intro k hk
  have lim : k < 1 := hk
  obtain rfl : k = 0 := by omega
  obtain ⟨u,hu,cu,wu,el,we⟩ := chosen_at (c:=block t) h rfl (show 13 < 16 by decide)
  rw [← we] at ctx
  have hit : (loadingEnd D (work D u) u)[Pulse.send D u 328 0 0]? =
      some (Load.witness u) := by
    unfold loadingEnd
    rw [ite_eq_left rfl]
    simp only [Pulse.send,readsLast,Load.drain,Load.wake,Load.waits,
      Load.expect,Load.tensor,picked,gate,el,↓reduceIte]
    rfl
  obtain ⟨atJ,paid⟩ := slice (load_path hu wu le_rfl) (ctx.loading hu wu le_rfl)
    hit (n:=Pulse.sendAt D u 328 0 0) rfl
  rw [← cu]
  exact ctx.credit (Pulse.wake_ticket hu wu el) rfl rfl atJ paid

theorem Clock.last152 (ctx : Clock σ D pos (8*(i+1)+8))
    (h : Active D t) (hw : Pulse.issuing t) (last : i+1 = work D t) :
    ¬Stopped σ D t (pos t) ((mmaBook D t).baseAt (i+1)+(sentLast D t i).length) := by
  have atI := (Pulse.drained152 hw last).hit
  simp only [↓reduceIte,lastTwo,List.length_append,List.length_cons,List.length_nil,
    Nat.add_sub_cancel] at atI
  intro stop
  have over : (plan D σ.H pos).Full Word.mode (.mb (block t) 152) (i+1) := by
    refine skipped (m:=i+1) ctx.emb (by decide) atI stop ?_
    intro j eq
    refine ctx.ready h (.pulse (.queryFree (i+1) hw) last.le (by simp) eq) ?_
    simp only [due]
    omega
  exact (not_lt.mpr last.ge) ((Circuit.queryFree (i+1) hw).last over)

theorem Clock.lastIssuer (ctx : Clock σ D pos (8*(i+1)+8))
    (h : Active D t) (hw : Pulse.issuing t) (last : i+1 = work D t)
    (lt : j < atStop D t) (poll : PollAt D t j) : ¬Stopped σ D t (pos t) j := by
  have prior := (ctx.lower (s:=8*(i+1)+4) (by omega)).emit (b:=false) h hw last.le
  have bound : i+1 < (mmaBook D t).count := by change i+1 < work D t-1+2; omega
  have end_ : work D t-1 = i := by omega
  simp only [edgeAt,emitEnd,Bool.false_eq_true,↓reduceIte,issuedPage,end_,lt_self_iff_false] at prior
  have finish : atStop D t = (mmaBook D t).baseAt (i+1) + (sentLast D t i).length + 2 := by
    rw [← emit_length D hw,show (mmaBook D t).count = i+1+1 from congrArg (·+2) end_,
      next_base,show (mmaBook D t).turn (i+1) = Issuer.a1446 D t i from by
        rw [last,Issuer.drain_at_work h.tiles.1,end_],lastTwo,List.length_append]
    simp [Nat.add_assoc]
  rcases lt_trichotomy j ((mmaBook D t).baseAt (i+1)+(sentLast D t i).length) with early|eq|late
  · exact prior j early
  · rw [eq]; exact ctx.last152 h hw last
  have atJ : (Main.actions D t)[j]? = some Issuer.after := by
    rw [show j = (mmaBook D t).baseAt (i+1)+((sentLast D t i).length+1) by omega]
    apply (mma_exact D hw.1 hw.2).get bound
    rw [last,Issuer.drain_at_work h.tiles.1,end_,lastTwo,
      List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
    rfl
  obtain ⟨_,_,_,_,_,_,hp⟩ := poll
  have same := congrFun (Act.localStep.inj (Option.some.inj (atJ.symm.trans hp)))
    ⟨[[.fence .tcAfter]],[]⟩
  obtain ⟨_,impossible⟩ := Eq.mp same rfl
  cases impossible

end Lachesis.Backward.Main.Forward
#print axioms Lachesis.Backward.Main.Forward.Clock.lastIssuer
#print axioms Lachesis.Backward.Main.Forward.Clock.woke
