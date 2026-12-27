import Kernels.SparseAttention.NamedSites
import Kernels.SparseAttention.SoftProgram

/-! # The initial zero turns on both softmax barriers -/

namespace Lachesis.SparseAttention.Named
open Front History

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {H : History k d}
  {i b : Nat} {jobs : List Nat}

private theorem before_start {x : Bar} (different : x ≠ .start)
    (early : i ≤ H.start t) (past : H.Past t i) (len : i ≤ (H.runs t).length) :
    turn (H.runs t) t.1 x i = 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h := past.mono (Nat.le_succ i)
    have hr := List.getElem?_eq_getElem (l := H.runs t) (i := i) len
    refine Eq.trans (no_turn hr ?_) (ih (by omega) h (by omega))
    intro u v mark
    rcases in_place hr h early with quiet|⟨_,w,_,_,_,eq⟩|⟨m,y,_,_,eq⟩
    · have event := quiet.2 _ (List.mem_of_getElem? mark.1) _ (List.mem_singleton_self _)
      have q : ∀ l ∈ [Loc.bar t.1 x.id], Away l := event.1
      exact (q _ (List.mem_singleton_self _)).1 t.1 x.id rfl
    · rw [eq] at mark
      have e := mark.1
      cases e
    · rw [eq] at mark
      exact other (t := t) (m := m) (pc := 125) (u := y) different.symm u v mark

theorem Clock.initial {mark : Nat → MbOp → Prop} (tr : Tree.Traced (H.runs t) mark 0 (Tree.program t jobs)) :
    Clock H t (initialMeetings t) 0 0 := by
  unfold Tree.program at tr
  obtain ⟨xs,pos,n,h,tr⟩ := tr.startup
  obtain ⟨w,ys,rfl,hs,_⟩ := tr.uncons
  have site : Soft.Site (w::ys) 0 (initialMeetings t-1) (Tree.bar t 125 .start .done) :=
    ⟨w,rfl,hs,trivial⟩
  obtain ⟨u,atRun⟩ := barAt (H := H) h.placed site
  have bell := barBell (H := H) atRun
  have count : 3 ≤ initialMeetings t := by unfold initialMeetings; split_ifs <;> decide
  have en : H.Entered t (pos 0) := ⟨initialMeetings t-1,u,by omega,atRun⟩
  intro j len past time
  have lt : pos 0 < j := by
    by_contra! le
    have := H.monotone le (List.getElem?_eq_some_iff.mp atRun).1.le
    have := bell.time
    omega
  have first := en.eq (past.mono lt.le)
  have same : (H.st t (pos 0+1)).meets = (H.st t j).meets := by
    rw [bell.next,time]
    omega
  rw [steady lt len past same,steady (b := .all) lt len past same]
  exact ⟨before_start (by unfold Soft.sync; split <;> decide) first.ge (past.mono lt) (lt.trans_le len),
    before_start (by decide) first.ge (past.mono lt) (lt.trans_le len)⟩

end Lachesis.SparseAttention.Named
#print axioms Lachesis.SparseAttention.Named.Clock.initial
