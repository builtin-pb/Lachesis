import Kernels.FA4Backward.Main.ForwardUsing
import Kernels.FA4Backward.Main.ForwardEdges
import Kernels.FA4Backward.Main.ForwardCeiling

/-! # Elections that must follow a loader or consumer poll

A probe of the old full word is between the empty test and the
same elected lane's expectation. The odd consumer casts its vote
after its own election. Counting meetings handles a stalled lane
that did not win the election. -/

namespace Lachesis.Backward.Main.Forward
open Front Setup Script Named

set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

variable {S : Launches} {D : Setup S} {σ : Stall S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {i j l d c k : Nat} {b : Bool} {z : Load.Feed}

private theorem compare_page (sw : SameWarp t u)
    (rt : z.roleOf b t) (ru : z.roleOf b u) (ok : z.Valid b (work D t) i)
    (lo : j ≤ ((z.book b D t).turn (z.sectionNo (work D t) i)).length)
    (step : meter ((z.book b D t).turn (z.sectionNo (work D t) i)) j <
      meter ((z.book b D u).turn (z.sectionNo (work D u) i)) l)
    (last : z.pageStart b D u i+l ≤ d) :
    slot D t (z.pageStart b D t i+j) < slot D u d := by
  have eq := work_eq D sw.2.1
  have ok' : z.Valid b (work D u) i := eq ▸ ok
  have len := ok'.bound
  unfold Load.Feed.pageStart at last
  rw [← eq] at len step last
  exact across (Load.Feed.book_exact D rt) (Load.Feed.book_exact D ru) ok.bound len
    (base_meter D sw z b _) lo step last

open Load Issuer.Odd in
private theorem voting (sw : SameWarp t u) (live : i < work D u) (loc : z.localWord = false)
    (odd : block u%2 ≠ 0) (kt : z ≠ .kt) :
    meter ((z.book false D t).turn (z.sectionNo (work D t) i)) (z.slot false D t i) <
      meter ((z.book false D u).turn (z.sectionNo (work D u) i)) (z.slot false D u i+2) := by
  simp only [Load.Feed.book,Load.Feed.slot,loc,sw.2.1,odd,Bool.false_eq_true,false_or,
    ↓reduceIte,oddBook,work_eq D sw.2.1]
  have casesZ : z = .q ∨ z = .g ∨ z = .qt := by
    cases z <;> simp_all [Load.Feed.localWord]
  rcases casesZ with rfl|rfl|rfl
  · cases i with
    | zero => exact Nat.zero_lt_one
    | succ i =>
      simp only [Load.Feed.sectionNo,reduceCtorEq,↓reduceIte,Book.sandwich,
        ite_eq_left (show i < work D u-1 from by omega)]
      by_cases et : lane t = leader D t <;> by_cases eu : lane u = leader D u <;>
        simp only [Issuer.Odd.step,Issuer.Odd.report,Load.Feed.oddSlot,Load.Feed.pickWidth,
          picked,gate,et,eu,Nat.succ_ne_zero,↓reduceIte] <;> exact Nat.lt_succ_self _
  · cases i with
    | zero =>
      by_cases et : lane t = leader D t <;> by_cases eu : lane u = leader D u <;>
        simp only [Load.Feed.sectionNo,reduceCtorEq,↓reduceIte,Book.sandwich,Issuer.Odd.start,
          Issuer.Odd.report,Load.Feed.oddSlot,Load.Feed.pickWidth,picked,gate,et,eu] <;>
        exact Nat.lt_succ_self _
    | succ i =>
      simp only [Load.Feed.sectionNo,reduceCtorEq,↓reduceIte,Book.sandwich,
        ite_eq_left (show i < work D u-1 from by omega)]
      by_cases et : lane t = leader D t <;> by_cases eu : lane u = leader D u <;>
        simp only [Issuer.Odd.step,Issuer.Odd.report,Load.Feed.oddSlot,Load.Feed.pickWidth,
          picked,gate,et,eu,Nat.succ_ne_zero,↓reduceIte] <;> exact Nat.lt_succ_self _
  simp only [Load.Feed.sectionNo,min_eq_left (show i+1 ≤ work D u from live),Book.sandwich,
    Load.Feed.oddSlot,↓reduceIte]
  split <;> exact Nat.zero_lt_one

theorem voted_later (h : Active D t) (hw : warp t = 12)
    (odd : block t%2 ≠ 0) (loc : z.localWord = false) (kt : z ≠ .kt)
    (sw : SameWarp t u) (hi : i < work D u) :
    slot D t (z.pollAt false D t i) < slot D u (z.voteAt D u i) := by
  have odd' : block u%2 ≠ 0 := sw.2.1 ▸ odd
  have role : z.roleOf false t := by simp [Load.Feed.roleOf,loc,hw]
  have peer : z.roleOf false u := by simp [Load.Feed.roleOf,loc,← sw.2.2,hw]
  have ok : z.Valid false (work D t) i :=
    ⟨by rw [work_eq D sw.2.1]; exact hi,fun bad => (kt bad).elim⟩
  refine compare_page sw role peer ok
    (List.getElem?_eq_some_iff.mp (Load.Feed.poll_index h ok)).1.le
    (voting sw hi loc odd' kt) ?_
  unfold Load.Feed.voteAt Load.Feed.pollAt
  split <;> omega

theorem consumer_later (h : Active D t) (role : z.roleOf false t)
    (sw : SameWarp t u) (tick : z.Ticket false D u c i k) :
    slot D t (z.pollAt false D t i) < slot D u (z.sendAt false D u i k) := by
  have kt : z ≠ .kt := fun bad => Bool.noConfusion (tick.kt bad).1
  have ok : z.Valid false (work D t) i := by rw [work_eq D sw.2.1]; exact tick.witness kt
  exact compare_page sw role tick.role ok
    (List.getElem?_eq_some_iff.mp (Load.Feed.poll_index h ok)).1.le
    (using_tile sw tick) le_rfl

theorem loader_later (sw : SameWarp t u) (hw : warp t = 13) (hi : i < work D u)
    (kt : z ≠ .kt)
    (lo : j ≤ ((Load.loadBook D t).turn (z.sectionNo (work D t) i)).length)
    (le : j ≤ z.slot true D t i + (if z = .qt ∨ 0 < i then 1 else 0)) :
    slot D t (z.pageStart true D t i+j) < slot D u (z.sendAt true D u i 0) := by
  have ok : z.Valid true (work D t) i :=
    ⟨by rw [work_eq D sw.2.1]; exact hi.le,fun bad => (kt bad).elim⟩
  refine compare_page (z:=z) (b:=true) sw hw (sw.2.2.symm.trans hw) ok lo
    (lt_of_le_of_lt (meter_mono _ le) (loading sw hi kt)) ?_
  cases i with
  | zero =>
    by_cases eq : z = .qt <;> simp [Load.Feed.sendAt,Load.Feed.send,eq,Nat.add_assoc]
  | succ i =>
    simp [Load.Feed.sendAt,Load.Feed.send,Nat.add_assoc]

end Lachesis.Backward.Main.Forward
#print axioms Lachesis.Backward.Main.Forward.loader_later
#print axioms Lachesis.Backward.Main.Forward.voted_later
