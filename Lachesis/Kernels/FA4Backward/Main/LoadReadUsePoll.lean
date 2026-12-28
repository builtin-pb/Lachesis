import Kernels.FA4Backward.Main.LoadReadSpots

/-! # The ready side of the loader intervals -/

namespace Lachesis.Backward.Main.Load.Feed
open Front Setup Main.Bundle

set_option maxHeartbeats 1400000
set_option maxRecDepth 16384

variable {S : Launches} {D : Setup S} {t : S.Thread} {i j : Nat} {z : Feed}

theorem prior_get {f g : List Act} {a : Act} (h : f[i]? = some a) :
    (f ++ g)[i]? = some a := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1,h]

theorem follow_get {f g : List Act} {a : Act} (h : g[i]? = some a) :
    (f ++ g)[f.length+i]? = some a := by
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,h]

theorem first_get {f g : List Act} {a : Act} :
    (f ++ (a::g))[f.length]? = some a := by
  rw [List.getElem?_append_right le_rfl,Nat.sub_self]
  rfl

theorem queue_get {f g : List Act} {a : Act} :
    (f ++ [a] ++ g)[f.length]? = some a := by
  rw [List.append_assoc,List.cons_append,List.nil_append]
  exact first_get

private theorem stat_poll (D : Setup S) (t : S.Thread) (i : Nat) (r : z.localWord = true) :
    (Compute.iteration D t i)[z.slot false D t i]? = some (z.poll false t i) := by
  have stat : z = .log ∨ z = .dot := by cases z <;> simp_all [localWord]
  rcases stat with rfl | rfl
  · simp only [Compute.iteration,Compute.probabilities,Compute.a1723,Compute.ctaWait,
      consume_parity]
    rfl
  simp only [Compute.iteration,List.append_assoc]
  change _[(Compute.probabilities D t i).length]? = _
  rw [List.getElem?_append_right le_rfl,Nat.sub_self]
  simp only [Compute.lowActs,Compute.a2375,Compute.ctaWait,consume_parity]
  rfl

open Main.Issuer (a1114 a1208 warm report turn waitAt a1446)

private theorem early_g (D : Setup S) (t : S.Thread) (even : block t%2 = 0) :
    (warm D t ++ [waitAt t 320 0])[Feed.g.slot false D t 0]? =
      some (Feed.g.poll false t 0) := by
  apply prior_get
  unfold warm
  iterate 6 apply prior_get
  let front := [waitAt t 0 0,waitAt t 72 1,Issuer.after] ++ a887 D t ++ report D t 833 64 ++ report D t 838 8
  have eq : Feed.g.slot false D t 0 = front.length := by
    simp only [slot,Bool.false_eq_true,even,or_true,↓reduceIte,front,List.length_append]
    rfl
  rw [eq]
  simp only [poll,testScope,localWord,even,Bool.false_eq_true,↓reduceIte]
  exact first_get

private theorem middle_qt (even : block t%2 = 0) (h : i < work D t-1) :
    (turn D t i)[Feed.qt.slot false D t i]? = some (Feed.qt.poll false t i) := by
  unfold turn
  apply prior_get
  apply prior_get
  let front := [waitAt t 0 ((i+1)%2)] ++ [waitAt t 152 ((i+1)%2)] ++ [Issuer.after] ++
    a1117 D t ++ report D t 1052 64 ++ report D t 1057 8
  have eq : Feed.qt.slot false D t i = front.length := by
    simp only [slot,Bool.false_eq_true,even,or_true,↓reduceIte,usingTile,h,front,List.length_append]
    rfl
  rw [eq]
  unfold a1114
  iterate 4 apply prior_get
  rw [List.getElem?_append_right (show front.length ≤ front.length from le_rfl),Nat.sub_self,List.getElem?_cons_zero]
  simp only [waitAt,consume_parity,poll,testScope,localWord,even,Bool.false_eq_true,↓reduceIte]
  rfl

private theorem last_qt (even : block t%2 = 0) (h : ¬ i < work D t-1) :
    (a1446 D t i)[Feed.qt.slot false D t i]? = some (Feed.qt.poll false t i) := by
  unfold a1446
  iterate 14 apply prior_get
  simp only [slot,usingTile,Bool.false_eq_true,even,or_true,h,↓reduceIte]
  rw [List.getElem?_append_right le_rfl,Nat.sub_self,List.getElem?_cons_zero]
  simp only [waitAt,consume_parity,poll,testScope,localWord,even,Bool.false_eq_true,↓reduceIte]
  rfl

private theorem relay_poll (D : Setup S) (t : S.Thread) (ok : z.Valid false (work D t) i)
    (tensor : ¬ z.localWord = true) (odd : block t%2 ≠ 0) :
    ((oddBook D t).turn (z.sectionNo (work D t) i))[z.slot false D t i]? =
      some (z.poll false t i) := by
  have hi : i < work D t := ok.1
  simp only [oddBook,slot,poll,testScope,odd,tensor,or_false,Bool.false_eq_true,↓reduceIte]
  by_cases qt : z = .qt
  · subst z
    rw [sectionNo,ite_eq_left rfl,min_eq_left (show i+1 ≤ work D t from hi),Book.sandwich]
    by_cases h : i < work D t-1
    · rw [ite_eq_left h]
      simp only [Issuer.Odd.step,Issuer.Odd.report,consume_parity]
      rfl
    rw [ite_eq_right h,show work D t-1 = i by omega]
    simp only [Issuer.Odd.endTile,Issuer.Odd.report,consume_parity]
    rfl
  rw [sectionNo,ite_eq_right qt]
  have planes : z = .q ∨ z = .g ∨ z = .kt := by
    cases z <;> simp_all only [localWord,not_true_eq_false,reduceCtorEq,
      Bool.false_eq_true,or_true,true_or,or_false,false_or]
  cases i with
  | zero =>
    rcases planes with rfl|rfl|rfl <;> try contradiction
    all_goals
      by_cases e : lane t = leader D t <;>
        simp only [Book.sandwich,Issuer.Odd.start,Issuer.Odd.report,picked,gate,
          pickWidth,oddSlot,e,↓reduceIte] <;> rfl
  | succ i =>
    rw [Book.sandwich,ite_eq_left (show i < work D t-1 by omega)]
    have noK : z ≠ .kt := by rintro rfl; exact Nat.succ_ne_zero i (ok.2 rfl).2
    rcases planes with rfl|rfl|rfl <;> try contradiction
    all_goals
      by_cases e : lane t = leader D t <;>
        simp only [Issuer.Odd.step,Issuer.Odd.report,picked,gate,pickWidth,oddSlot,
          e,Nat.succ_ne_zero,↓reduceIte,consume_parity] <;> rfl

theorem use_poll (D : Setup S) (t : S.Thread) (ok : z.Valid false (work D t) i) :
    ((z.book false D t).turn (z.sectionNo (work D t) i))[z.slot false D t i]? =
      some (z.poll false t i) := by
  have hi : i < work D t := ok.1
  unfold book
  rw [ite_eq_right (by decide : ¬false = true)]
  split
  next stat =>
    have ne : z ≠ .qt := by rintro rfl; contradiction
    rw [sectionNo,ite_eq_right ne]
    exact stat_poll D t _ stat
  next tensor =>
    by_cases even : block t%2 = 0
    case neg => rw [ite_eq_right even]; exact relay_poll D t ok tensor even
    rw [ite_eq_left even]
    simp only [mmaBook]
    by_cases qt : z = .qt
    · subst z
      rw [sectionNo,ite_eq_left rfl,min_eq_left (show i+1 ≤ work D t from hi),Book.sandwich]
      by_cases last : i < work D t-1
      · rw [ite_eq_left last]
        exact middle_qt even last
      rw [ite_eq_right last]
      have eq : work D t-1 = i := by omega
      rw [eq]
      exact last_qt even last
    have planes : z = .q ∨ z = .g ∨ z = .kt := by
      cases z <;> simp_all only [localWord,not_true_eq_false,reduceCtorEq,
        Bool.false_eq_true,or_true,true_or,or_false,false_or]
    rw [sectionNo,ite_eq_right qt]
    rcases planes with rfl | rfl | rfl
    · simp only [slot,poll,testScope,localWord,Bool.false_eq_true,even,or_true,↓reduceIte]
      cases i with
      | zero => rfl
      | succ i =>
        rw [Book.sandwich,ite_eq_left (show i < work D t-1 by omega)]
        simp only [turn,a1114,waitAt,consume_parity]
        rfl
    · cases i with
      | zero => exact early_g D t even
      | succ i =>
        rw [Book.sandwich,ite_eq_left (show i < work D t-1 by omega),turn]
        apply prior_get
        simp only [slot,poll,testScope,localWord,Bool.false_eq_true,even,or_true,↓reduceIte]
        change _[(a1114 D t i).length]? = _
        rw [List.getElem?_append_right le_rfl,Nat.sub_self]
        simp only [a1208,waitAt,consume_parity]
        rfl
    rw [(ok.2 rfl).2,Book.sandwich]
    simp only [slot,poll,testScope,localWord,Bool.false_eq_true,even,or_true,↓reduceIte]
    change _[(warm D t).length]? = _
    exact first_get

end Lachesis.Backward.Main.Load.Feed
#print axioms Lachesis.Backward.Main.Load.Feed.use_poll
