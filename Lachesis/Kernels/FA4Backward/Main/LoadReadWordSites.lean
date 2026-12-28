import Kernels.FA4Backward.Main.LoadReadWindows

/-! # Absolute indices of the source and return words in the MMA warp -/

namespace Lachesis.Backward.Main.Issuer
open Front Setup Load Chunks Main.Bundle

set_option maxHeartbeats 330000
set_option maxRecDepth 12288
set_option linter.unusedSimpArgs false

variable {S : Launches} {D : Setup S} {t : S.Thread} {i j k : Nat} {z : Feed}

theorem head_words (el : lane t = leader D t) (even : block t%2 = 0) :
    Feed.q.pollAt false D t 0 = site D t 0 ∧
    Feed.g.pollAt false D t 0 = site D t 19 ∧
    Feed.kt.pollAt false D t 0 = site D t 52 ∧
    Feed.q.sendAt false D t 0 0 = site D t 18 ∧
    Feed.g.sendAt false D t 0 0 = site D t 51 := by
  simp only [Feed.pollAt,Feed.sendAt,Feed.pageStart,Feed.book,Feed.localWord,even,or_true,
    Feed.sectionNo,Feed.send,Feed.slot,Feed.sendBack,Feed.sendQ,Feed.usingTile,start_site,
    (warm_sites el).1,reduceCtorEq,Bool.false_eq_true,↓reduceIte]
  have n : (a887 D t).length = 12 := by
    simp only [a887,score,eight,picked,gate,el,↓reduceIte]; rfl
  have m (pc p : Nat) : (report D t pc p).length = 2 := by
    simp only [report,picked,gate,el,↓reduceIte]; rfl
  simp only [n,m,site]
  exact ⟨by omega,by omega,by omega,by omega,by omega⟩

theorem next_words (el : lane t = leader D t) (even : block t%2 = 0) (hi : i+1 < work D t) :
    Feed.q.pollAt false D t (i+1) = site D t (53+98*i) ∧
    Feed.g.pollAt false D t (i+1) = site D t (53+98*i+33) ∧
    Feed.qt.pollAt false D t i = site D t (53+98*i+16) ∧
    Feed.q.sendAt false D t (i+1) 0 = site D t (53+98*i+15) ∧
    Feed.g.sendAt false D t (i+1) 0 = site D t (53+98*i+97) ∧
    Feed.qt.sendAt false D t i 0 = site D t (53+98*i+32) := by
  simp only [Feed.pollAt,Feed.sendAt,Feed.pageStart,Feed.book,Feed.localWord,even,or_true,
    Feed.sectionNo,Feed.send,Feed.slot,Feed.sendBack,Feed.usingTile,Feed.sendQ,
    min_eq_left hi.le,show i < work D t-1 by omega,
    page_site el (show i < work D t by omega),(turn_sites el i).1,
    Nat.add_sub_cancel,Nat.add_one_ne_zero,reduceCtorEq,Bool.false_eq_true,↓reduceIte]
  have n : (a1114 D t i).length = 33 := by
    simp only [a1114,a1117,aK,score,kv,eight,report,picked,gate,el,↓reduceIte]
    rfl
  have w : (a1117 D t).length = 9 := by
    simp only [a1117,score,eight,picked,gate,el,↓reduceIte]
    rfl
  have r (pc p : Nat) : (report D t pc p).length = 2 := by
    simp only [report,picked,gate,el,↓reduceIte]; rfl
  simp only [r,w,n,site]
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩

theorem last_word (el : lane t = leader D t) (even : block t%2 = 0) (hi : i+1 = work D t) :
    Feed.qt.pollAt false D t i = site D t (53+98*i+2) := by
  simp only [Feed.pollAt,Feed.pageStart,Feed.book,Feed.localWord,even,or_true,
    Feed.sectionNo,Feed.slot,Feed.usingTile,
    min_eq_left hi.le,show ¬i < work D t-1 by omega,
    page_site el (show i < work D t by omega),
    report,picked,gate,el,reduceCtorEq,Bool.false_eq_true,↓reduceIte,List.length_cons,
    List.length_nil,site]
  omega

end Lachesis.Backward.Main.Issuer
#print axioms Lachesis.Backward.Main.Issuer.next_words
