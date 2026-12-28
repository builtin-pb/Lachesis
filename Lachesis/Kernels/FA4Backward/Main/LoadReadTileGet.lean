import Kernels.FA4Backward.Main.LoadReadWidths
import Kernels.FA4Backward.Main.LoadReadUsePoll
import Kernels.FA4Backward.Main.LoadReadFull

/-! # Elected lane positions for the loader's actual tensor records -/

namespace Lachesis.Backward.Main.Load.Feed
open Front Setup

set_option maxRecDepth 16384
set_option maxHeartbeats 350000
set_option linter.unusedSimpArgs false

variable {S : Launches} {D : Setup S} {t : S.Thread} {i j : Nat} {f : Tile.Plane}

def seat (t : S.Thread) (f : Tile.Plane) (i j : Nat) :=
  copySeat f (tileNo f i) (splitNo f j) (block t%2)

def tensorAt (D : Setup S) (t : S.Thread) (f : Tile.Plane) (i j : Nat) :=
  (channel f).sendAt true D t (tileNo f i) (seat t f i j)

private theorem locate {l : List Act} {n pc a : Nat} (el : lane t = leader D t)
    (hn : n = l.length+1) :
    (l ++ tensor D t pc f a j)[n]? =
      some (.tile D t (f.load D t a j) (f.start j) f.barrier) := by
  rw [hn]
  apply follow_get
  simp only [tensor,picked,gate,el,↓reduceIte]
  rfl

private theorem initial_tile (el : lane t = leader D t) (hi : 0 < work D t)
    (ne : f ≠ .qt) (hj : j < 2) :
    (start D t)[(channel f).send true D t 0 (seat t f 0 j)]? =
      some (.tile D t (f.load D t (firstTile D t) j) (f.start j) f.barrier) := by
  have width : pickWidth D t = 2 := ite_eq_left el
  have rank := Nat.mod_lt (block t) Nat.two_pos
  dsimp only [start]
  cases f
  case qt => exact (ne rfl).elim
  case' k =>
    by_cases e : j = 0
    case' pos =>
      subst j
      iterate 15 apply prior_get
      refine locate el ?_
    case' neg =>
      rw [show j = 1 by omega]
      iterate 14 apply prior_get
      refine locate el ?_
  case' v =>
    by_cases e : j = 0
    case' pos =>
      subst j
      iterate 8 apply prior_get
      refine locate el ?_
    case' neg =>
      rw [show j = 1 by omega]
      iterate 7 apply prior_get
      refine locate el ?_
  case' q =>
    by_cases e : j = 0
    case' pos =>
      subst j
      iterate 13 apply prior_get
      refine locate el ?_
    case' neg =>
      rw [show j = 1 by omega]
      iterate 12 apply prior_get
      refine locate el ?_
  case' gt =>
    by_cases e : j = 0
    case' pos =>
      subst j
      iterate 5 apply prior_get
      refine locate el ?_
    case' neg =>
      rw [show j = 1 by omega]
      iterate 4 apply prior_get
      refine locate el ?_
  case' g =>
    iterate 6 apply prior_get
    refine locate (j:=0) el ?_
  case' kt =>
    refine locate (j:=0) el ?_
  all_goals
    simp only [List.length_append,List.length_nil,List.length_cons,Feed.nFull_eq,ne_eq,reduceCtorEq,not_false_eq_true,and_true,
      Segment.expect_width,Segment.tensor_width,Segment.stats_width,seat,send,slot,loading,
      tileNo,splitNo,copySeat,localWord,channel,width,ite_eq_right hi.ne,
      (show ∀ x y : Nat, (if 2-block t%2+x = 0 then 0 else y) = y from
        fun x y => ite_eq_right (by omega)),
      Nat.one_ne_zero,Bool.false_eq_true,↓reduceIte]
    omega

private theorem steady_tile (el : lane t = leader D t) (hi : i+1 < work D t)
    (vary : f = .q ∨ f = .g ∨ f = .gt) (hj : j < 2) :
    (step D t i)[(channel f).send true D t (i+1) (seat t f (i+1) j)]? =
      some (.tile D t (f.load D t (firstTile D t+i+1) j) (f.start j) f.barrier) := by
  have rank := Nat.mod_lt (block t) Nat.two_pos
  generalize hr : block t%2 = r at rank
  interval_cases r
  all_goals
    have width : pickWidth D t = 2 := ite_eq_left el
    simp only [send,slot,loading,ite_eq_right hi.ne,Nat.add_one_ne_zero,seat,
      nFull_eq,localWord,ne_eq,not_true_eq_false,and_false,↓reduceIte,width,hr,Nat.one_ne_zero,↓reduceIte,step,tensor,expect,stats,picked,gate,el]
    rcases vary with rfl|rfl|rfl <;> interval_cases j <;>
      simp only [copySeat,tileNo,channel,localWord,splitNo,Nat.add_one_ne_zero,↓reduceIte] <;> rfl

private theorem trans_tile (el : lane t = leader D t) (hi : i < work D t) (j : Nat) :
    ((loadBook D t).turn (i+1))[Feed.qt.send true D t i (seat t .qt i j)]? =
      some (.tile D t (Tile.Plane.qt.load D t (firstTile D t+i) j) 99328 304) := by
  have rank := Nat.mod_lt (block t) Nat.two_pos
  generalize hr : block t%2 = r at rank
  have width : pickWidth D t = 2 := ite_eq_left el
  have place : Feed.qt.slot true D t i = 0 := by
    unfold slot loading
    simp only [ite_eq_right hi.ne,↓reduceIte]
    by_cases e : i = 0 <;> simp [e]
  simp only [send,place,loadBook,Book.sandwich,seat,hr,nFull_eq,localWord,ne_eq,not_true_eq_false,and_false,↓reduceIte,width]
  split
  · interval_cases r <;>
      simp only [step,tensor,expect,stats,picked,gate,el,hr,copySeat,tileNo,splitNo,↓reduceIte] <;> rfl
  have last : work D t-1 = i := by omega
  have eq : D.c.tiles-1 = firstTile D t+i := by unfold work at last hi; omega
  rw [last]
  interval_cases r <;>
    simp only [drain,eq,waits,tensor,expect,picked,gate,el,hr,copySeat,tileNo,splitNo,↓reduceIte] <;> rfl

theorem tile_get (el : lane t = leader D t) (hw : warp t = 13)
    (hi : i < work D t) (hj : j < 2) (f : Tile.Plane) :
    (Main.actions D t)[tensorAt D t f i j]? =
      some (.tile D t (f.load D t (firstTile D t+i) j) (f.start j) f.barrier) := by
  unfold tensorAt sendAt pageStart
  simp only [book,↓reduceIte]
  apply (load_exact D hw).get
  · have lt : tileNo f i < work D t := by cases f <;> simp [tileNo] <;> omega
    simp only [loadBook,sectionNo]
    split <;> omega
  by_cases trans : f = .qt
  · subst f
    simp only [tileNo,sectionNo,channel,↓reduceIte,min_eq_left (show i+1 ≤ work D t from hi)]
    exact trans_tile el hi j
  have zero : 0 < work D t := by omega
  have plain : channel f ≠ .qt := by cases f <;> first | decide | contradiction
  simp only [sectionNo,ite_eq_right plain]
  cases i with
  | zero =>
    have eq : tileNo f 0 = 0 := by cases f <;> rfl
    rw [eq]
    exact initial_tile el zero trans hj
  | succ k =>
    by_cases single : f = .k ∨ f = .v ∨ f = .kt
    · have warm := initial_tile el zero trans hj
      rcases single with rfl|rfl|rfl <;> exact warm
    have vary : f = .q ∨ f = .g ∨ f = .gt := by
      cases f <;> simp_all
    have eq : tileNo f (k+1) = k+1 := by rcases vary with rfl|rfl|rfl <;> rfl
    rw [eq]
    simp only [loadBook,Book.sandwich,ite_eq_left (show k < work D t-1 by omega)]
    exact steady_tile el hi vary hj

end Lachesis.Backward.Main.Load.Feed
#print axioms Lachesis.Backward.Main.Load.Feed.tile_get
