import Kernels.FA4Backward.Main.ForwardLoadNext

/-! # Locate the expectation in the loader's initial, middle and last pages -/

namespace Lachesis.Backward.Main.Forward
open Front Setup Script Named Load

set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

variable {S : Launches} {D : Setup S} {σ : Stall S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {i j n k m r p c : Nat} {b : Bool}

open Load.Feed
variable {z : Load.Feed} {pc : Nat} {l : List Act} {a : Act}

private theorem freeArm (el : lane t = leader D t) (eq : n = l.length+2) :
    (l ++ (a :: Load.expect D t pc p k))[n]? =
      some (.signal (sharedBytes (block t) p 8) .cta .release k) := by
  rw [eq]
  apply follow_get
  simp only [Load.expect,picked,gate,el,↓reduceIte]
  rfl


private theorem repeatedArm {b : Act} (el : lane t = leader D t)
    (eq : n = l.length+3) :
    (l ++ (a :: b :: Load.expect D t pc p k))[n]? =
      some (.signal (sharedBytes (block t) p 8) .cta .release k) := by
  rw [eq]
  apply follow_get
  simp only [Load.expect,picked,gate,el,↓reduceIte]
  rfl

private theorem atOne (el : lane t = leader D t) (eq : n = l.length+1) :
    (l ++ Load.expect D t pc p k)[n]? =
      some (.signal (sharedBytes (block t) p 8) .cta .release k) := by
  rw [eq]
  apply follow_get
  simp only [Load.expect,picked,gate,el,↓reduceIte]
  rfl

private theorem beginArm (el : lane t = leader D t)
    (hi : 0 < work D t) (ne : z ≠ .qt) :
    (Load.start D t)[z.send true D t 0 0]? =
      some (.signal (sharedBytes (block t) z.ready 8) .cta .release (parts z.ready 0).sum) := by
  dsimp only [Load.start]
  cases z
  case qt => exact (ne rfl).elim
  case' q =>
    iterate 16 apply prior_get
    refine freeArm el ?_
  case' g =>
    iterate 9 apply prior_get
    refine freeArm el ?_
  case' log =>
    iterate 11 apply prior_get
    refine freeArm el ?_
  case' dot =>
    iterate 3 apply prior_get
    refine freeArm el ?_
  case' kt =>
    apply prior_get
    refine atOne el ?_
  all_goals
    simp only [List.length_append,List.length_nil,List.length_cons,reduceCtorEq,
      Segment.expect_width,Segment.tensor_width,Segment.stats_width,Load.Feed.send,Load.Feed.slot,
      Load.Feed.loading,ne_eq,not_false_eq_true,true_and,ite_eq_right hi.ne,↓reduceIte]
  all_goals omega


private theorem midArm (el : lane t = leader D t)
    (hi : i+1 < work D t)
    (ne : z ≠ .qt) (kt : z ≠ .kt) :
    (Load.step D t i)[z.send true D t (i+1) 0]? =
      some (.signal (sharedBytes (block t) z.ready 8) .cta .release (parts z.ready (i+1)).sum) := by
  dsimp only [Load.step]
  cases z
  case qt => exact (ne rfl).elim
  case kt => exact (kt rfl).elim
  case' q =>
    iterate 10 apply prior_get
    refine repeatedArm el ?_
  case' g =>
    iterate 5 apply prior_get
    refine repeatedArm el ?_
  case' log =>
    iterate 7 apply prior_get
    refine repeatedArm el ?_
  case' dot =>
    apply prior_get
    refine repeatedArm el ?_
  all_goals
    simp only [List.length_append,List.length_cons,reduceCtorEq,
      Segment.expect_width,Segment.tensor_width,Segment.stats_width,Load.Feed.send,Load.Feed.slot,
      Load.Feed.loading,ne_eq,false_and,ite_eq_right hi.ne,Nat.succ_ne_zero,↓reduceIte]
    omega

theorem armAt (el : lane t = leader D t) (hw : warp t = 13)
    (hi : i < work D t) (kt : z = .kt → i = 0) :
    (Main.actions D t)[z.sendAt true D t i 0]? =
      some (.signal (sharedBytes (block t) z.ready 8) .cta .release (parts z.ready i).sum) := by
  unfold sendAt pageStart
  apply (load_exact D hw).get (i:=z.sectionNo (work D t) i)
  · simp only [loadBook,sectionNo]
    split <;> omega
  by_cases qt : z = .qt
  · subst z
    simp only [sectionNo,↓reduceIte,min_eq_left (show i+1 ≤ work D t from hi),
      loadBook,Book.sandwich,Load.Feed.send,Load.Feed.slot,Load.Feed.loading,
      ne_eq,not_true_eq_false,and_false,ite_eq_right hi.ne,ite_self,Nat.add_zero]
    split <;>
      simp only [Load.step,Load.drain,Load.expect,picked,gate,el,↓reduceIte] <;> rfl
  rw [sectionNo,ite_eq_right qt]
  cases i with
  | zero => exact beginArm el hi qt
  | succ i =>
    simp only [loadBook,Book.sandwich,ite_eq_left (show i < work D t-1 by omega)]
    exact midArm el hi qt (fun eq => Nat.succ_ne_zero i (kt eq))

theorem Clock.armed (ctx : Clock σ D pos (due z.ready i)) (h : Active D t)
    (hi : i < work D t) (kt : z = .kt → i = 0) :
    ∃ a, (plan D σ.H pos).arr (.mb (block t) z.ready) i 0 a := by
  obtain ⟨u,hu,c,w,el,we⟩ := chosen_at (c:=block t) h rfl (show 13 < 16 by decide)
  have tick := arm_ticket hu w el (hi.trans_eq we.symm) kt
  obtain ⟨_,a,hr,ev⟩ := fired (ctx.sent tick w) (armAt el w tick.turn kt)
  rw [← c]
  exact ⟨a,.inl (tick.arm rfl hr ev)⟩

end Lachesis.Backward.Main.Forward
#print axioms Lachesis.Backward.Main.Forward.Clock.armed
