import Kernels.FA4Backward.Main.LoadReadSpots

/-! # Parities and action indices of all 13th-warp waits -/

namespace Lachesis.Backward.Main.Load.Feed
open Front Setup

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

variable {S : Launches} {D : Setup S} {t : S.Thread} {i : Nat} {z : Feed}

private theorem beforeEnd {f g : List Act} {a : Act} (h : f[i]? = some a) :
    (f ++ g)[i]? = some a := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1,h]

private theorem first_in {f g : List Act} {a : Act} (e : i = f.length) :
    (f ++ (a::g))[i]? = some a := by
  rw [e,List.getElem?_append_right le_rfl,Nat.sub_self]
  rfl

theorem pick_width (D : Setup S) (t : S.Thread) (pc : Nat) (x : Act) :
    (picked D t pc [x]).length = pickWidth D t := by
  unfold picked gate pickWidth
  split <;> rfl

private theorem initial_poll (D : Setup S) (t : S.Thread) (n : Nat) (hn : 0 < n)
    (hq : z ≠ .qt) (hk : z ≠ .kt) :
    (start D t)[z.loading (pickWidth D t) n 0]? =
      some (z.poll true t 0) := by
  unfold loading
  rw [ite_eq_right hn.ne,ite_eq_left rfl]
  cases z <;> try contradiction
  all_goals unfold start
  case q => rfl
  case' g => iterate 9 apply beforeEnd
  case' log => iterate 11 apply beforeEnd
  case' dot => iterate 3 apply beforeEnd
  all_goals
    apply first_in
    simp only [List.length_append,List.length_cons,List.length_nil,
      expect,stats,tensor,pick_width]
    omega

private theorem middle_poll (D : Setup S) (t : S.Thread) (n i : Nat) (hn : i+1 < n)
    (hq : z ≠ .qt) (hk : z ≠ .kt) :
    (step D t i)[z.loading (pickWidth D t) n (i+1)]? =
      some (z.poll true t (i+1)) := by
  unfold loading
  rw [ite_eq_right hn.ne,ite_eq_right (Nat.succ_ne_zero _)]
  cases z <;> try contradiction
  all_goals simp only [step,wait,consume_parity]
  case' q => iterate 10 apply beforeEnd
  case' g => iterate 5 apply beforeEnd
  case' log => iterate 7 apply beforeEnd
  case' dot => apply beforeEnd
  all_goals
    apply first_in
    simp only [List.length_append,List.length_cons,List.length_nil,
      expect,stats,tensor,pick_width]
    omega

private theorem last_poll (D : Setup S) (t : S.Thread) (i : Nat) (hk : z ≠ .kt) :
    (drain D t i)[z.loading (pickWidth D t) (i+1) (i+1)]? =
      some (z.poll true t (i+1)) := by
  unfold loading
  rw [ite_eq_left rfl]
  have same : Phase.odd .parity ((i+2)%2) = ((i+1)%2 == 0) := produce_parity (i+1)
  cases z <;> try contradiction
  all_goals
    by_cases e : lane t = leader D t <;>
      simp only [drain,wake,tensor,expect,picked,gate,pickWidth,e,
        ↓reduceIte,waits,wait,same,consume_parity] <;> rfl

theorem load_poll (h : Active D t) (ok : z.Valid true (work D t) i) :
    ((loadBook D t).turn (z.sectionNo (work D t) i))[z.slot true D t i]? =
      some (z.poll true t i) := by
  have hi : i ≤ work D t := ok.1
  have hk : z ≠ .kt := fun eq => Bool.noConfusion (ok.2 eq).1
  have pos := h.tiles.1
  simp only [loadBook,slot,↓reduceIte]
  by_cases endTile : i = work D t
  · have ix : z.sectionNo (work D t) i = work D t-1+1 := by
      unfold sectionNo
      split <;> omega
    rw [ix,Book.sandwich,ite_eq_right (lt_irrefl _)]
    have eq : work D t-1+1 = work D t := by omega
    simpa only [eq,endTile] using last_poll D t (work D t-1) hk
  have lt : i < work D t := by omega
  by_cases qt : z = .qt
  · subst z
    rw [sectionNo,ite_eq_left rfl,min_eq_left (show i+1 ≤ work D t from lt),loading,ite_eq_right endTile,Book.sandwich]
    have head : Phase.odd .parity ((i+1)%2) = (i%2 == 0) := produce_parity _
    by_cases last : i < work D t-1
    · rw [ite_eq_left last]
      simp only [step,wait,head]
      cases i <;> rfl
    rw [ite_eq_right last]
    have eq : work D t-1 = i := by omega
    rw [eq]
    simp only [drain,wait,head]
    cases i <;> rfl
  rw [sectionNo,ite_eq_right qt]
  cases i with
  | zero => exact initial_poll D t _ pos qt hk
  | succ i =>
    rw [Book.sandwich,ite_eq_left (show i < work D t-1 by omega)]
    exact middle_poll D t _ _ lt qt hk

end Lachesis.Backward.Main.Load.Feed
#print axioms Lachesis.Backward.Main.Load.Feed.load_poll
