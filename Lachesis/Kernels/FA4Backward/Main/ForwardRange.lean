import Kernels.FA4Backward.Main.ForwardMatch
import Kernels.FA4Backward.Main.ForwardBlock

/-! # Transporting the strict predecessors of a meeting

Inside each warp the common slot order respects the cut at the second
visit to barrier 5 or at relinquish. Every inner counted barrier lies
strictly before this cut. -/

namespace Lachesis.Backward.Main.Forward
open Front Setup Exec Script Warp Named

set_option maxRecDepth 12288
set_option maxHeartbeats 1000000

variable {S : Launches} {D : Setup S} {t u : S.Thread} {a : Act}
  {i j k : Nat} {p : Point} {b : BarId}

theorem inside.prior (mid : inside D t i) (lt : j < i) : inside D t j :=
  ⟨fun hw => lt.trans (mid.1 hw),fun hw => lt.trans (mid.2 hw)⟩

theorem slot_mono (le : i ≤ j) : slot D t i ≤ slot D t j := by
  by_contra! bad
  obtain ⟨k,hk,a,x,ha,hx,eq⟩ := slot_before bad
  exact (slot_lt ha hx (lt_of_lt_of_le hk le)).ne eq

theorem marks_mono (le : i ≤ j) : (marks D t i).length ≤ (marks D t j).length := by
  have cut : (actions D t).take j =
      (actions D t).take i ++ ((actions D t).take j).drop i := by
    conv => lhs; rw [← List.take_append_drop i ((actions D t).take j), List.take_take,
      Nat.min_eq_left le]
  unfold marks
  rw [cut,List.filterMap_append,List.length_append]
  exact Nat.le_add_right ..

open private early from Kernels.FA4Backward.Main.ForwardEnd in
theorem inside.peer (mid : inside D t i)
    (h : Active D t) (hu : Active D u) (same : SameWarp t u)
    (ha : (actions D t)[i]? = some a) (hp : point a = some p)
    (eq : slot D u j = slot D t i) : inside D u j := by
  have back := show SameWarp u t from ⟨same.1.symm,same.2.1.symm,same.2.2.symm⟩
  have deny {n k : Nat} (lt : i < n) (sync : slot D t n ≤ slot D u k)
      (bad : k ≤ j) : False := by
    have e := slot_lt ha hp lt
    have f := slot_mono (D:=D) (t:=u) bad
    omega
  constructor
  · intro hw
    by_contra! bad
    have e : point (release false u) = some (.check 1595 0) := rfl
    obtain ⟨d,y,hy,hp,slots⟩ := Named.peer (release_at D hw false) e back
    obtain rfl := early hy (hp.trans e.symm)
    exact deny (mid.1 (same.2.2.trans hw)) slots.le bad
  intro low
  by_contra! bad
  have lt := same.2.2.trans_lt low
  have eqT := close_slot h (seat lt.le)
  have eqU := close_slot hu (seat low.le)
  have all : (actions D t).filterMap point = (actions D u).filterMap point :=
    Main.agree D same
  rw [all,same.2.2] at eqT
  exact deny (mid.2 lt) (Nat.add_right_cancel (eqT.trans eqU.symm)).le bad

theorem before_close (h : Active D t)
    (st : Seat t b) (small : 1 ≤ b.val ∧ b.val ≤ 4) (tag : Tag D t b i true) :
    inside D t i := by
  have low : warp t < 12 := by
    rcases four_or_eight st small with ⟨_,lt⟩|⟨⟨_,lt⟩,_⟩ <;> omega
  refine ⟨fun hw => False.elim (by omega),fun _ => ?_⟩
  obtain ⟨pc,ha⟩ := tag.2
  rcases lt_trichotomy i (atClose D t) with lt|rfl|gt
  · exact lt
  · obtain ⟨_,_,_,atC⟩ := closing h (seat low.le)
    have e := congrArg (Option.bind · point) (ha.symm.trans atC)
    have ne : b.val = 5 := (Point.check.inj (Option.some.inj e)).2
    omega
  have lt := (List.getElem?_eq_some_iff.mp ha).1
  obtain ⟨xs,eq⟩ := all_exit h
  rw [atClose,ite_eq_right (by omega : warp t ≠ 12)] at gt
  rw [eq,List.length_append,List.length_singleton] at gt lt
  rw [eq,List.getElem?_append_right (by omega),show i-xs.length = 0 by omega] at ha
  cases ha

end Lachesis.Backward.Main.Forward
#print axioms Lachesis.Backward.Main.Forward.before_close
