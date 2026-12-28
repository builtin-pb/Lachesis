import Kernels.FA4Backward.Main.LoadReadMark

/-! # The remote contributions at the even rank

A local full test by every lane precedes the elected lane's remote
arrival. Only Q, G and the last Qᵗ include the release before voting. -/

namespace Lachesis.Backward.Main.Load
open Front Setup Main.Issuer

set_option maxHeartbeats 500000
set_option maxRecDepth 16384

variable {S : Launches} {D : Setup S} {t : S.Thread} {i j pc n p : Nat} {r : Bool}

private theorem report_width (D : Setup S) (t : S.Thread) (pc p i : Nat) (r : Bool) :
    (Odd.report D t pc p i r).length =
      if r then 2*Feed.pickWidth D t else 1+Feed.pickWidth D t := by
  by_cases e : lane t = leader D t <;> cases r <;>
    simp [Odd.report,picked,gate,Feed.pickWidth,e]

private theorem label_odd (h : Active D t) (hw : warp t = 12) (odd : block t%2 ≠ 0)
    (z : Feed) (tile : z.localWord = false)
    (turn : i < work D t) (first : z = .kt → i = 0)
    (rel : z.releases (work D t) i = r)
    (idx : n = z.pollAt false D t i) :
    Labeled D t n (Odd.report D t pc z.ready i r) := by
  have role : z.roleOf false t := by simp [Feed.roleOf,hw,tile]
  have ok : z.Valid false (work D t) i := ⟨turn,fun e => ⟨rfl,first e⟩⟩
  have peer : z.extra (block t-block t%2) 1 := by
    have even : (block t-block t%2)%2 = 0 := by omega
    simp [Feed.extra,tile,even]
  unfold Odd.report
  refine Tagged.cons (.inr ?_) (Tagged.cons (.inl .elect) (Tagged.optional fun picked => ?_))
  · rw [idx]
    simpa only [Feed.poll,Feed.phase,Feed.testScope,tile,odd,Feed.offset,
      Feed.consume_parity,Bool.not_false,Bool.false_eq_true,↓reduceIte] using Label.poll h role ok
  have vote := Label.vote (Feed.vote_ticket h hw odd picked turn tile first) peer
  rw [Feed.voteAt,rel,← idx] at vote
  cases r
  · exact Tagged.one vote
  exact Tagged.cons (.inl .fence) (Tagged.one vote)

private theorem odd_start (h : Active D t) (hw : warp t = 12) (odd : block t%2 ≠ 0) :
    Labeled D t ((oddBook D t).baseAt 0) (Odd.start D t) := by
  have hi := h.tiles.1
  unfold Odd.start
  refine Tagged.append (Tagged.append
    (label_odd (r:=true) h hw odd .q rfl hi (by simp) rfl ?_)
    (label_odd (r:=true) h hw odd .g rfl hi (by simp) rfl ?_))
    (label_odd (r:=false) h hw odd .kt rfl hi (by simp) rfl ?_)
  all_goals
    simp only [Feed.pollAt,Feed.pageStart,Feed.book,Feed.localWord,odd,
      Feed.sectionNo,Feed.slot,Feed.oddSlot,List.length_append,report_width,
      Bool.false_eq_true,or_false,reduceCtorEq,↓reduceIte] <;> omega

private theorem odd_step (h : Active D t) (hw : warp t = 12) (odd : block t%2 ≠ 0)
    (hi : i+1 < work D t) :
    Labeled D t ((oddBook D t).baseAt (i+1)) (Odd.step D t i) := by
  have lo : i < work D t := by omega
  have skip : Feed.qt.releases (work D t) i = false := by
    simp [Feed.releases,show i ≠ work D t-1 by omega]
  unfold Odd.step
  refine Tagged.append (Tagged.append
    (label_odd h hw odd .qt rfl lo (by simp) skip ?_)
    (label_odd (r:=true) h hw odd .q rfl hi (by simp) rfl ?_))
    (label_odd (r:=true) h hw odd .g rfl hi (by simp) rfl ?_)
  all_goals
    simp only [Feed.pollAt,Feed.pageStart,Feed.book,Feed.localWord,odd,
      Feed.sectionNo,Feed.slot,Feed.oddSlot,List.length_append,report_width,
      Bool.false_eq_true,or_false,reduceCtorEq,min_eq_left hi.le,
      Nat.add_one_ne_zero,↓reduceIte] <;> omega

private theorem odd_end (h : Active D t) (hw : warp t = 12) (odd : block t%2 ≠ 0)
    (last : i+1 = work D t) :
    Labeled D t ((oddBook D t).baseAt (i+1)) (Odd.endTile D t i) := by
  have lo : i < work D t := by omega
  have release : Feed.qt.releases (work D t) i = true := by
    simp [Feed.releases,show i = work D t-1 by omega]
  unfold Odd.endTile
  refine label_odd h hw odd .qt rfl lo (by simp) release ?_
  simp [Feed.pollAt,Feed.pageStart,Feed.book,Feed.localWord,odd,
    Feed.sectionNo,Feed.slot,Feed.oddSlot,min_eq_left last.le]

theorem odd_tag (h : Active D t) (hw : warp t = 12) (odd : block t%2 ≠ 0) :
    Labeled D t ((lead D t).length+(Issuer.start t).length) (Odd.program D t) := by
  have positive := h.tiles.1
  have through :
      Labeled D t (oddBook D t).pre.length ((oddBook D t).page (work D t-1+2)) := by
    refine Tagged.loop (b:=oddBook D t) ?_
    rintro (_|i) hi
    · exact odd_start h hw odd
    dsimp only [oddBook,Book.sandwich]
    by_cases mid : i < work D t-1
    · rw [if_pos mid]
      exact odd_step h hw odd (show i+1 < work D t by omega)
    rw [if_neg mid]
    have eq : i = work D t-1 := by omega
    subst i
    exact odd_end h hw odd (show work D t-1+1 = work D t by omega)
  simpa only [oddBook,Book.page,Book.span,Odd.program,Odd.rounds,Issuer.more,
    List.length_append,List.append_assoc] using through

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.odd_tag
