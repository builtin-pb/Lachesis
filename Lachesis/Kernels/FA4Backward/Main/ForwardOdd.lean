import Kernels.FA4Backward.Main.ForwardLoops
import Kernels.FA4Backward.Main.ForwardClock
import Kernels.FA4Backward.Main.LoadReadVote

/-! # Rank-one W12 votes are available once the local fill is complete

This side has no multiply and ends with one Qᵗ vote. A cut contains
all votes on the selected page, including release fences. -/

namespace Lachesis.Backward.Main.Forward
open Front Setup Script Named Load

set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

variable {S : Launches} {D : Setup S} {σ : Stall S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {i j n r pc : Nat} {z : Load.Feed} {b : Bool}

def Voting (D : Setup S) (i : Nat) (t : S.Thread) :=
  warp t = 12 ∧ block t%2 ≠ 0 ∧ i ≤ (oddBook D t).count

theorem vote_length (D : Setup S) (odd : block t%2 ≠ 0) :
    (oddBook D t).baseAt (oddBook D t).count = atStop D t := by
  simp only [Book.baseAt,oddBook,Book.page,Book.span,lead,Issuer.start,atStop,atTake,
    Issuer.leg,odd,↓reduceIte,Issuer.Odd.program,Issuer.more,Issuer.Odd.rounds,
    List.length_append,List.length_cons,List.length_nil]
  omega

theorem vote_band (D : Setup S) (i : Nat) :
    Band D (Voting D i) (edgeAt (oddBook D) i (fun _ => [])) where
  bound {t} _ w _ lt := by
    have le := base_le (oddBook D t) w.2.2
    rw [vote_length D w.2.1] at le
    exact ⟨fun _ => lt.trans_le le,fun low => by rw [w.1] at low; omega⟩
  joint {_ _ _} _ w _ _ st _ small := (isolated st small w.1.ge).elim
  lanes {t u} _ w _ sw := by
    have wu : Voting D i u := by
      refine ⟨sw.2.2.symm.trans w.1,by rw [← sw.2.1]; exact w.2.1,?_⟩
      simpa only [oddBook,work_eq D sw.2.1] using w.2.2
    refine ⟨wu,?_⟩
    rw [edgeAt,edgeAt,votes (through_all (odd_exact D w.1 w.2.1) w.2.2),
      votes (through_all (odd_exact D wu.1 wu.2.1) wu.2.2)]
    simpa only [Load.Feed.book,Load.Feed.localWord,w.2.1,wu.2.1,Bool.false_eq_true,
      List.filterMap_nil,List.length_nil,Nat.add_zero,↓reduceIte] using base_meter D sw .q false i

private theorem acknowledge (ctx : Clock σ D pos r) (h : Active D t) (hw : warp t = 12)
    (odd : block t%2 ≠ 0) (z : Load.Feed) (tensor : z.localWord = false)
    (hi : i < work D t) (single : z = .kt → i = 0)
    (time : 8*(if z = .qt then i+1 else i) < r)
    (atI : n = z.pollAt false D t i) :
    Clear σ D pos t n (Issuer.Odd.report D t pc z.ready i b) := by
  have role : z.roleOf false t := by simpa [Load.Feed.roleOf,tensor] using hw
  refine Tagged.cons (.inr (ctx.load h role ⟨hi,fun e => ⟨rfl,single e⟩⟩ ?_ atI)) ?_
  · intro j eq
    change j+1 = i+1 at eq
    obtain rfl := Nat.succ.inj eq
    cases z <;> simp [Load.Feed.offset,Load.Feed.localWord,Load.Feed.ready,due,odd] at tensor time ⊢ <;>
      exact time
  refine Tagged.cons (.inl .elect) (Tagged.optional fun _ => ?_)
  cases b
  · exact Tagged.one .post
  exact Tagged.cons (.inl .fence) (Tagged.one .post)

private theorem vote_size (D : Setup S) (t : S.Thread) (pc p i : Nat) (b : Bool) :
    (Issuer.Odd.report D t pc p i b).length =
    if b then 2*Load.Feed.pickWidth D t else 1+Load.Feed.pickWidth D t := by
  cases b <;> by_cases el : lane t = leader D t <;>
    simp [Issuer.Odd.report,picked,gate,el,Load.Feed.pickWidth]

theorem Clock.oddTurn (ctx : Clock σ D pos (8*i+1)) (h : Active D t) (hw : warp t = 12)
    (odd : block t%2 ≠ 0) (hi : i ≤ work D t) :
    Clear σ D pos t ((oddBook D t).baseAt i) ((oddBook D t).turn i) := by
  cases i with
  | zero =>
    have lo := h.tiles.1
    change Clear _ _ _ _ _ (Issuer.Odd.start D t)
    unfold Issuer.Odd.start
    refine Tagged.append ?_ (acknowledge ctx h hw odd .kt rfl lo (by simp) (by decide) ?_)
    refine Tagged.append ?_ (acknowledge ctx h hw odd .g rfl lo (by simp) (by decide) ?_)
    refine acknowledge ctx h hw odd .q rfl lo (by simp) (by decide) ?_
    all_goals simp [Load.Feed.pollAt,Load.Feed.pageStart,Load.Feed.book,Load.Feed.localWord,
      odd,Load.Feed.sectionNo,Load.Feed.slot,Load.Feed.oddSlot,vote_size] <;> omega
  | succ i =>
    change Clear _ _ _ _ _ (if i < work D t-1 then Issuer.Odd.step D t i else
      Issuer.Odd.endTile D t (work D t-1))
    split
    · next more =>
      have live : i+1 < work D t := by omega
      unfold Issuer.Odd.step
      refine Tagged.append ?_ (acknowledge ctx h hw odd .g rfl live (by simp) (by simp) ?_)
      refine Tagged.append ?_ (acknowledge ctx h hw odd .q rfl live (by simp) (by simp) ?_)
      refine acknowledge ctx h hw odd .qt rfl hi (by simp) (by simp) ?_
      all_goals simp [Load.Feed.pollAt,Load.Feed.pageStart,Load.Feed.book,Load.Feed.localWord,
        odd,Load.Feed.sectionNo,Load.Feed.slot,Load.Feed.oddSlot,vote_size,min_eq_left hi] <;> omega
    rw [show work D t-1 = i by omega]
    refine acknowledge ctx h hw odd .qt rfl hi (by simp) (by simp) ?_
    simp [Load.Feed.pollAt,Load.Feed.pageStart,Load.Feed.book,Load.Feed.localWord,
      odd,Load.Feed.sectionNo,Load.Feed.slot,Load.Feed.oddSlot,min_eq_left hi]

theorem Clock.voted (ctx : Clock σ D pos (8*i+1)) (h : Active D t) (hw : warp t = 12)
    (odd : block t%2 ≠ 0) (hi : i ≤ work D t) :
    Passed σ D pos t ((oddBook D t).baseAt (i+1)) := by
  have lo := h.tiles.1
  have last : i+1 ≤ (oddBook D t).count := by change i+1 ≤ work D t-1+2; omega
  refine cross ctx.before ctx.emb (vote_band D (i+1))
    (fun {_} _ w => through_all (odd_exact D w.1 w.2.1) w.2.2)
    (fun {_} hu w _ lt _ s => issuer_start hu w.1 ctx.before _ ?_ s.pending)
    ?_ (fun _ _ _ => Tagged.empty) h ⟨hw,odd,last⟩
  · change _ < (lead _ _ ++ Issuer.start _).length at lt
    simp only [lead,List.length_append,List.length_cons,List.length_nil] at lt
    exact lt
  intro u hu w j hj
  have bound : i+1 ≤ work D u-1+2 := w.2.2
  have := hu.tiles.1
  exact (ctx.lower (s:=8*j+1) (by omega)).oddTurn hu w.1 w.2.1 (by omega)

end Lachesis.Backward.Main.Forward
#print axioms Lachesis.Backward.Main.Forward.Clock.voted
