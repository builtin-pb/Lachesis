import Kernels.FA4Backward.Main.ForwardClock
import Kernels.FA4Backward.Main.ForwardWorkers

/-! # Loader credits and the five additional drain waits -/

namespace Lachesis.Backward.Main.Forward
open Front Setup Script Named Load

set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

variable {S : Launches} {D : Setup S} {σ : Stall S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {i j n k m r p c : Nat} {b : Bool}


theorem Clock.empty (ctx : Clock σ D pos r) (h : Active D t)
    (hw : warp t = 13) (z : Load.Feed) (ne : z ≠ .kt) (hi : i ≤ work D t)
    (lt : 8*(if z = .qt then i+1 else i) ≤ r)
    {a : Act} (eq : n = z.pollAt true D t i) : Charge σ D pos t n a := by
  refine ctx.load (z:=z) (i:=i) (b:=true) h hw ⟨hi,fun e => (ne e).elim⟩ ?_ eq
  intro j hj
  change j+1 = i at hj
  cases z <;> first | contradiction | simp only [Load.Feed.offset,Load.Feed.ready,
    Bool.not_true,Bool.false_eq_true,reduceCtorEq,↓reduceIte,Nat.reduceAdd,due] at lt ⊢ <;> omega

theorem Clock.priorFull (ctx : Clock σ D pos r) (h : Active D t) (hw : warp t = 13)
    (z : Load.Feed) (ok : z.Probe (work D t) i) (lt : 8*(if z = .qt then i+1 else i) ≤ r)
    {a : Act} (eq : n = z.probeAt D t i) : Charge σ D pos t n a := by
  refine ctx.probe h hw ok ?_ eq
  intro j hj
  rcases ok with ⟨rfl,_⟩|⟨rfl|rfl,_,_⟩ <;>
    simp only [Load.Feed.ready,reduceCtorEq,↓reduceIte,due] at lt ⊢ <;>
    split <;> omega

theorem Clock.load0 (ctx : Clock σ D pos r) (h : Active D t) (hw : warp t = 13) :
    Clear σ D pos t ((loadBook D t).baseAt 0) (Load.start D t) := by
  have hi := h.tiles.1
  dsimp only [Load.start]
  refine Tagged.append ?_ Forward.tensor
  refine Tagged.append ?_ Forward.arm
  refine Tagged.append ?_ statistic
  refine Tagged.append ?_ (Tagged.cons (.inr (ctx.empty h hw .dot (by decide) hi.le (by simp) ?_)) Forward.arm)
  refine Tagged.append ?_ Forward.tensor
  refine Tagged.append ?_ Forward.tensor
  refine Tagged.append ?_ Forward.tensor
  refine Tagged.append ?_ Forward.tensor
  refine Tagged.append ?_ Forward.tensor
  refine Tagged.append ?_ (Tagged.cons (.inr (ctx.empty h hw .g (by decide) hi.le (by simp) ?_)) Forward.arm)
  refine Tagged.append ?_ statistic
  refine Tagged.append ?_ (Tagged.cons (.inr (ctx.empty h hw .log (by decide) hi.le (by simp) ?_)) Forward.arm)
  refine Tagged.append ?_ Forward.tensor
  refine Tagged.append ?_ Forward.tensor
  refine Tagged.append ?_ Forward.tensor
  refine Tagged.append ?_ Forward.tensor
  refine Tagged.append ?_ (Tagged.cons (.inr (ctx.empty h hw .q (by decide) hi.le (by simp) ?_)) Forward.arm)
  refine (Tagged.clear (Off.one .broadcast))
  all_goals
    simp only [List.length_append,List.length_cons,List.length_nil,Load.Feed.probeAt,Load.Feed.probeSlot,
      Segment.tensor_width,Segment.stats_width,Segment.expect_width,Load.Feed.pollAt,Load.Feed.pageStart,
      Load.Feed.book,Load.Feed.sectionNo,Load.Feed.slot,Load.Feed.loading,reduceCtorEq,
      ite_eq_right hi.ne,↓reduceIte]
    try omega


theorem Clock.loadMore (ctx : Clock σ D pos (8*(i+1))) (h : Active D t)
    (hw : warp t = 13) (hi : i+1 < work D t) :
    Clear σ D pos t ((loadBook D t).baseAt (i+1)) (Load.step D t i) := by
  have lo : i < work D t := by omega
  dsimp only [Load.step]
  refine Tagged.append ?_ statistic
  refine Tagged.append ?_ (Tagged.cons (.inr (ctx.empty h hw .dot (by decide) hi.le (by simp) ?_))
    (Tagged.cons (.inl .fence) Forward.arm))
  refine Tagged.append ?_ Forward.tensor
  refine Tagged.append ?_ Forward.tensor
  refine Tagged.append ?_ Forward.tensor
  refine Tagged.append ?_ (Tagged.cons (.inr (ctx.empty h hw .g (by decide) hi.le (by simp) ?_))
    (Tagged.cons (.inr (ctx.priorFull (i:=i+1) h hw .g (.inr ⟨.inr rfl,by omega,hi.le⟩) (by simp) ?_)) Forward.arm))
  refine Tagged.append ?_ statistic
  refine Tagged.append ?_ (Tagged.cons (.inr (ctx.empty h hw .log (by decide) hi.le (by simp) ?_))
    (Tagged.cons (.inl .fence) Forward.arm))
  refine Tagged.append ?_ Forward.tensor
  refine Tagged.append ?_ Forward.tensor
  refine Tagged.append ?_ (Tagged.cons (.inr (ctx.empty h hw .q (by decide) hi.le (by simp) ?_))
    (Tagged.cons (.inr (ctx.priorFull (i:=i+1) h hw .q (.inr ⟨.inl rfl,by omega,hi.le⟩) (by simp) ?_)) Forward.arm))
  refine Tagged.append ?_ Forward.tensor
  refine (Tagged.cons (.inr (ctx.empty h hw .qt (by decide) lo.le (by simp) ?_))
    (Tagged.cons (.inr (ctx.priorFull (i:=i) h hw .qt (.inl ⟨rfl,lo⟩) (by simp) ?_)) Forward.arm))
  all_goals
    simp only [List.length_append,List.length_cons,List.length_nil,Load.Feed.probeAt,Load.Feed.probeSlot,
      Segment.tensor_width,Segment.stats_width,Segment.expect_width,Load.Feed.pollAt,Load.Feed.pageStart,
      Load.Feed.book,Load.Feed.sectionNo,Load.Feed.slot,Load.Feed.loading,reduceCtorEq,
      hi.ne,lo.ne,min_eq_left hi.le,Nat.add_one_ne_zero,ite_self,↓reduceIte]
    try omega

theorem Clock.lastLoad (ctx : Clock σ D pos (8*work D t)) (h : Active D t)
    (hw : warp t = 13) :
    Clear σ D pos t ((loadBook D t).baseAt (work D t)) (readsLast D t) := by
  have hi := h.tiles.1
  have last : work D t-1+1 = work D t := Nat.sub_add_cancel hi
  have prev : work D t-1 < work D t := by omega
  unfold readsLast
  refine Tagged.append ?_ (Tagged.cons (.inr (ctx.priorFull h hw .q
    (.inr ⟨.inl rfl,hi,le_rfl⟩) (by simp) ?_))
      (Tagged.cons (.inr (ctx.priorFull h hw .g (.inr ⟨.inr rfl,hi,le_rfl⟩) (by simp) ?_)) watcher))
  refine Tagged.append (Tagged.cons (.inr (ctx.empty h hw .qt (by decide) prev.le
    (by simp [last]) ?_)) (Tagged.cons (.inr (ctx.priorFull h hw .qt
      (.inl ⟨rfl,prev⟩) (by simp [last]) ?_)) Forward.arm)) Forward.tensor
  all_goals
    simp only [Load.Feed.pollAt,Load.Feed.pageStart,Load.Feed.book,Load.Feed.sectionNo,
      Load.Feed.slot,Load.Feed.loading,last,min_self,prev.ne,ite_self,↓reduceIte,Nat.add_zero,
      Load.Feed.probeAt,Load.Feed.probeSlot,Segment.tensor_width,Segment.expect_width,
      List.length_append,List.length_cons,reduceCtorEq]
    try omega

theorem Clock.loaded (ctx : Clock σ D pos (8*i)) (h : Active D t)
    (hw : warp t = 13) (hi : i < work D t) :
    Clear σ D pos t ((loadBook D t).baseAt i) ((loadBook D t).turn i) := by
  cases i with
  | zero => exact ctx.load0 h hw
  | succ i =>
    dsimp only [loadBook,Book.sandwich]
    rw [ite_eq_left (show i < work D t-1 by omega)]
    exact ctx.loadMore h hw hi

theorem Clock.loading (ctx : Clock σ D pos (8*i)) (h : Active D t)
    (hw : warp t = 13) (hi : i ≤ work D t) :
    Passed σ D pos t (edgeAt (loadBook D) i (loadingEnd D i) t) := by
  refine cross ctx.before ctx.emb (loading_band D i)
    (fun {_} hu w => load_path hu w.1 w.2)
    (fun {_} hu _ _ lt _ => ctx.opened _ hu _ lt) ?_ ?_ h ⟨hw,hi⟩
  · intro u hu w j hj
    exact (ctx.lower (s:=8*j) (by omega)).loaded hu w.1 (hj.trans_le w.2)
  intro u hu w
  unfold loadingEnd
  split
  · next eq => subst i; exact ctx.lastLoad hu w.1
  exact ctx.loaded hu w.1 (w.2.lt_of_ne (by assumption))

theorem Clock.drain (ctx : Clock σ D pos (8*(work D t+1))) (h : Active D t)
    (hw : warp t = 13) :
    Clear σ D pos t (edgeAt (loadBook D) (work D t) (loadingEnd D (work D t)) t)
      (Load.waits t (work D t-1)) := by
  have post (z : Load.Feed) (hne : z ≠ .kt) {a : Act} {n : Nat}
      (eq : n = z.pollAt true D t (work D t)) : Charge σ D pos t n a :=
    ctx.empty h hw z hne le_rfl (by split <;> omega) eq
  refine Tagged.cons (.inr (post .q (by decide) ?_)) (Tagged.cons
    (.inr (post .log (by decide) ?_)) (Tagged.cons (.inr (post .qt (by decide) ?_))
      (Tagged.cons (.inr (post .g (by decide) ?_)) (Tagged.one (post .dot (by decide) ?_)))))
  all_goals
    simp only [edgeAt,loadingEnd,readsLast,Load.wake,Segment.expect_width,Load.Feed.pick_width,List.length_append,List.length_cons,
      Load.Feed.probeAt,Load.Feed.probeSlot,Segment.tensor_width,Load.Feed.pollAt,Load.Feed.pageStart,
      Load.Feed.book,Load.Feed.sectionNo,Load.Feed.slot,Load.Feed.loading,reduceCtorEq,
      min_eq_right (Nat.le_succ _),↓reduceIte]
    try omega

end Lachesis.Backward.Main.Forward
#print axioms Lachesis.Backward.Main.Forward.Clock.loading
#print axioms Lachesis.Backward.Main.Forward.Clock.drain
