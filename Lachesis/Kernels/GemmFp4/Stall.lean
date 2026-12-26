import Proofs.Kit.Protocol.Prefix
import Kernels.GemmFp4.Window
import Proofs.Kit.Warp.Idle

/-! # Locating all stopped lanes

In a single launch with no cancellation, a thread stopped for good
is at a blocking access or has run out of instructions. Only the
restriction to completed events is assumed admitted. -/
namespace Lachesis.GemmFp4
open Front
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000
variable {ℓ : KLaunch}

/-- This text cannot cancel a cluster. All lanes of a complete run exit. -/
theorem no_cancel (t : Thread ℓ) : ((ℓ.prog text.program).env t).NoCancel := by
  have code : (text.program.body.all fun gi => !(gi.2 matches .tryCancel ..)) = true := by by_reduction
  intro g dest mb cm mem
  have := List.all_eq_true.mp code (g,.tryCancel dest mb cm) mem
  cases this

/-- A cut at a putative hang. The numbers count entire returned records,
so events in the very next record can already have taken place. -/
structure Stall (ℓ : KLaunch) where
  runs : Thread ℓ → List (StepOut Loc)
  run : (ℓ.prog text.program).Runs runs
  E : Type
  X : Exec (ids (Thread ℓ) Nat Nat Loc) E
  exec : (ℓ.prog text.program).Executes runs X
  D : E → Prop
  hang : X.HangAt D
  H : Exec (ids (Thread ℓ) Nat Nat Loc) {e // D e}
  restriction : X.RestrictsTo D H
  admitted : H.Admitted
  blocked : ∀ b, X.WaitsAt D b → X.Blocked D H b
  stop : Thread ℓ → Nat
  atStop : ∀ t, (∃ b k x, X.WaitsAt D b ∧ X.ev b = .own t (t,stop t) k x) ∨
    ((∀ e, X.thOf e = some t → D e) ∧ stop t = (runs t).length ∧
      ∃ s, Run ((ℓ.prog text.program).env t) ((ℓ.prog text.program).env t).start (runs t) s ∧
        ∀ r y, ¬Valid ((ℓ.prog text.program).env t) s r y)
  quiet : ∀ e t r k, D e → X.ev e ≠ .own t r k .fail

namespace Stall
theorem exists_of_hangs (hang : (ℓ.prog text.program).Hangs) : Nonempty (Stall ℓ) := by
  classical
  obtain ⟨runs,co,E,X,D,R,hx,hh,quiet,atEnd⟩ := hang
  have h := hh.whole
  obtain ⟨H,res,ad,blocked⟩ := h.2.2.2.2
  have hr : (ℓ.prog text.program).Runs runs :=
    ⟨fun t => (atEnd t).imp fun _ step => step.1,co⟩
  have cut (t : Thread ℓ) : ∃ i, (∃ b k x, X.WaitsAt D b ∧ X.ev b = .own t (t,i) k x) ∨
      ((∀ e, X.thOf e = some t → D e) ∧ i = (runs t).length ∧
        ∃ s, Run ((ℓ.prog text.program).env t) ((ℓ.prog text.program).env t).start (runs t) s ∧
          ∀ r y, ¬Valid ((ℓ.prog text.program).env t) s r y) := by
    by_cases paused : ∃ b, X.WaitsAt D b ∧ X.thOf b = some t
    · obtain ⟨b,wait,who⟩ := paused
      obtain ⟨u,q,k,x,ev⟩ := Exec.blocks_thread wait.2.1
      obtain rfl : u = t := by simpa [Exec.thOf,ev] using who
      obtain ⟨i,_,_,rfl,_⟩ := hx.upTo.own_at ev
      exact ⟨i,.inl ⟨b,k,x,wait,ev⟩⟩
    have done := h.done_if_no_wait (t := t) fun b w e => paused ⟨b,w,e⟩
    obtain ⟨s,v,why⟩ := atEnd t
    refine ⟨_,.inr ⟨done,rfl,s,v,(why done).resolve_right ?_⟩⟩
    rintro ⟨e,u,q,r,_,ev,_⟩
    exact hx.noCancel no_cancel hr.1 e u q r ev
  choose stop atStop using cut
  exact ⟨runs,hr,E,X,hx,D,h,H,res,ad,fun b hb => blocked b hb trivial,stop,atStop,quiet⟩

variable (C : Stall ℓ)
include C

theorem waiting : ∃ t, C.stop t < (C.runs t).length := by
  obtain ⟨e,⟨t,r,k,x,ev⟩,later⟩ := C.hang.2.2.2.1
  refine ⟨t,?_⟩
  rcases C.atStop t with ⟨b,u,y,_,hb⟩|⟨done,_⟩
  · obtain ⟨_,_,_,eq,row,_⟩ := C.exec.upTo.own_at hb
    cases eq
    exact (List.getElem?_eq_some_iff.mp row).1
  exact (later (done e (by simp [Exec.thOf,ev]))).elim

theorem limit (t : Thread ℓ) : C.stop t ≤ (C.runs t).length := by
  rcases C.atStop t with ⟨b,u,y,_,hb⟩|⟨_,eq,_⟩
  · obtain ⟨_,_,_,eq,row,_⟩ := C.exec.upTo.own_at hb
    cases eq
    exact (List.getElem?_eq_some_iff.mp row).1.le
  exact eq.le

theorem window : Window ℓ text.program C.runs C.H C.stop := by
  classical
  have before := C.exec.before C.hang
  have done {t : Thread ℓ} {i k : Nat} {x : Ev Loc} {e : C.E}
      (lt : i < C.stop t) (at_ : C.X.ev e = .own t (t,i) k x) : C.D e := by
    rcases C.atStop t with ⟨b,u,y,w,hb⟩|⟨all,_⟩
    · exact w.2.2 _ (C.exec.upTo.order at_ hb (.inl lt))
    exact all e (by simp [Exec.thOf,at_])
  refine ⟨C.exec.performs before C.restriction,?_,?_,?_,.inr ?_⟩
  · intro e t i k x ev n u j y old hit
    obtain ⟨a,ha⟩ := C.exec.own_event hit
    have po := C.exec.upTo.order ha (C.restriction.own_iff.mp ev) old
    exact ⟨⟨a,before _ _ e.2 po⟩,C.restriction.own ha⟩
  · intro e t i k x ev
    have he := C.restriction.own_iff.mp ev
    rcases C.atStop t with ⟨b,u,y,w,hb⟩|⟨_,eq,_⟩
    · exact Nat.le_of_not_lt fun lt => w.1 (before b _ e.2 (C.exec.upTo.order hb he (.inl lt)))
    obtain ⟨_,_,_,same,row,_⟩ := C.exec.upTo.own_at he
    cases same
    exact (List.getElem?_eq_some_iff.mp row).1.le.trans eq.ge
  · intro t i k j x lt hit
    obtain ⟨e,he⟩ := C.exec.own_event hit
    exact ⟨⟨e,done lt he⟩,C.restriction.own he⟩
  intro t i r lt row
  apply Bool.eq_false_iff.mpr
  intro bad
  obtain ⟨st,at_,mem⟩ := StepOut.fails_iff.mp bad
  obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp at_
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp mem
  have hit : ownAt C.runs t i k j = some .fail := by simp [ownAt,row,hk,hj]
  obtain ⟨e,he⟩ := C.exec.own_event hit
  exact C.quiet _ _ _ _ (done lt he) he

end Stall
end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.Stall.exists_of_hangs
#print axioms Lachesis.GemmFp4.Stall.window
