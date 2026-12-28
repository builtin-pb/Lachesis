import Kernels.FA4Backward.Main.LoadReadTicket
import Kernels.FA4Backward.Main.LoadReadLoadPoll

/-! # Return labels after the consuming poll -/

namespace Lachesis.Backward.Main.Load.Feed.Ticket
open Front Setup Exec Main.Bundle

set_option maxHeartbeats 1500000
set_option maxRecDepth 16384

variable {S : Launches} {D : Setup S} {t : S.Thread}
  {i j k r c : Nat} {z : Feed}

theorem chosen_mma (h : z.Ticket false D t c i k) (ne : z.localWord = false) :
    lane t = leader D t := by
  have who := h.chosen
  simpa [selected,ne] using who

theorem chosen_stat (h : z.Ticket false D t c i k) (localw : z.localWord = true) :
    lane t = 0 ∧ warp t = 4+k := by
  have who := h.chosen
  simpa [selected,localw] using who

private theorem usage_stat (h : z.Ticket false D t c i k) (w : z.localWord = true) :
    z.usingTile D t i < z.sendBack D t i ∧
      z.sendBack D t i < (Compute.iteration D t i).length := by
  have lane0 := (h.chosen_stat w).1
  cases z <;> try contradiction
  case log =>
    simp only [usingTile,sendBack,Compute.iteration,Compute.probabilities,Compute.a1723,
      List.length_append,List.length_cons,List.length_nil]
    omega
  case dot =>
    simp only [usingTile,sendBack,Compute.iteration,Compute.send,Compute.a2735,
      Compute.releaseRow,gate,lane0,↓reduceIte,List.length_append,List.length_cons,List.length_nil]
    omega

open Main.Issuer (turn a1114 a1208 a1398 a1446 report warm)

private theorem usage_mma (h : z.Ticket false D t c i k) (ne : z.localWord = false) :
    z.usingTile D t i < z.sendBack D t i ∧
      z.sendBack D t i < ((mmaBook D t).turn (z.sectionNo (work D t) i)).length := by
  have hi := h.turn
  have chosen := h.chosen_mma ne
  have width : pickWidth D t = 2 := ite_eq_left chosen
  have nk : z ≠ .kt := fun eq => Bool.noConfusion (h.kt eq).1
  by_cases qt : z = .qt
  · subst z
    simp only [mmaBook,sectionNo,↓reduceIte,min_eq_left (show i+1 ≤ work D t from hi),
      Book.sandwich,usingTile,sendBack]
    by_cases last : i < work D t-1
    · simp only [last,↓reduceIte,Issuer.turn,a1114,a1208,List.length_append,List.length_cons,
        List.length_nil,report,pick_width,width]
      omega
    simp only [last,↓reduceIte]
    have e : work D t-1 = i := by omega
    rw [e]
    simp only [a1446,List.length_append,List.length_cons,List.length_nil,report,pick_width,width]
    omega
  simp only [mmaBook,sectionNo,ite_eq_right qt]
  cases i with
  | zero =>
    cases z <;> try contradiction
    all_goals
      simp only [Book.sandwich,usingTile,sendBack,sendQ,↓reduceIte,warm,List.length_append,
        List.length_cons,List.length_nil,report,pick_width,width]
      omega
  | succ i =>
    rw [Book.sandwich,ite_eq_left (show i < work D t-1 by omega)]
    cases z <;> try contradiction
    all_goals
      simp only [usingTile,sendBack,sendQ,Nat.add_one_ne_zero,↓reduceIte,Nat.add_sub_cancel,
        Issuer.turn,a1114,a1208,a1398,List.length_append,List.length_cons,List.length_nil,
        report,pick_width,width]
      omega

theorem use_bound (h : z.Ticket false D t c i k) :
    z.slot false D t i < z.send false D t i k ∧
    z.send false D t i k < ((z.book false D t).turn (z.sectionNo (work D t) i)).length := by
  cases e : z.localWord
  · simp only [send,slot,book,e,h.even e,Bool.false_eq_true,or_true,↓reduceIte]
    exact h.usage_mma e
  simp only [send,slot,book,e,Bool.false_eq_true,true_or,↓reduceIte]
  have it := h.usage_stat e
  have ne : z ≠ .qt := by rintro rfl; contradiction
  rw [sectionNo,ite_eq_right ne]
  exact it

end Lachesis.Backward.Main.Load.Feed.Ticket
#print axioms Lachesis.Backward.Main.Load.Feed.Ticket.use_bound
