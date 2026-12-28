import Kernels.FA4Backward.Main.LoadReadTicket
import Kernels.FA4Backward.Main.LoadReadLoadPoll

/-! # Each send lies inside its tile interval

Each arm and each copy occupies a separate election. A refill
also has one extra test, or one proxy for a statistic. -/

namespace Lachesis.Backward.Main.Load.Feed.Ticket
open Front Setup Exec Main.Bundle

set_option maxHeartbeats 1800000
set_option maxRecDepth 16384

variable {S : Launches} {D : Setup S} {t : S.Thread}
  {i j k r c : Nat} {z : Feed} {b : Bool}

theorem width (h : z.Ticket true D t c i k) : pickWidth D t = 2 :=
  ite_eq_left (show lane t = leader D t from h.chosen)

theorem limit_home (h : z.Ticket true D t c i k) :
    k < z.count true (block t) i := by
  have origin := h.blockEq
  simp only [fromBlock,↓reduceIte] at origin
  split at origin
  · next v =>
    have good := (extra_eq.mp v).2
    have nonempty : 0 < (parts z.ready i).length := by
      cases z <;> cases i <;> exact of_decide_eq_true rfl
    have := full_pos (block t) z.ready
    simp only [count,↓reduceIte]
    omega
  rw [origin]; exact h.limit

private theorem send_bound (h : z.Ticket true D t c i k) :
    z.send true D t i k < ((loadBook D t).turn (z.sectionNo (work D t) i)).length := by
  have hw := h.width
  have pos := h.turn
  have room := h.limit_home
  have kt : z = .kt → i = 0 := fun eq => (h.kt eq).2
  by_cases qt : z = .qt
  · subst z
    simp only [loadBook,sectionNo,↓reduceIte,min_eq_left (show i+1 ≤ work D t from pos),
      Book.sandwich,send,slot,loading,ite_eq_right pos.ne,hw]
    simp only [count,ready,parts,List.length_cons,List.length_nil,↓reduceIte] at room ⊢
    split_ifs <;>
      simp only [step,drain,wake,waits,List.length_append,List.length_cons,List.length_nil,
        expect,tensor,stats,pick_width,hw] <;> omega
  simp only [loadBook,sectionNo,ite_eq_right qt,send,slot,loading,ite_eq_right pos.ne,hw,
    ↓reduceIte]
  cases i with
  | zero =>
    simp only [Book.sandwich,start,List.length_append,List.length_cons,List.length_nil,
      expect,tensor,stats,pick_width,hw]
    cases z <;> try contradiction
    all_goals
      simp only [count,ready,parts,List.length_append,List.length_cons,List.length_nil,
        ne_eq,reduceCtorEq,not_false_eq_true,true_and,↓reduceIte] at room ⊢
      split_ifs <;> omega
  | succ i =>
    rw [Book.sandwich,ite_eq_left (show i < work D t-1 by omega)]
    simp only [step,List.length_append,List.length_cons,
      expect,tensor,stats,pick_width,hw]
    have noK : z ≠ .kt := fun eq => Nat.succ_ne_zero i (kt eq)
    cases z <;> try contradiction
    all_goals
      simp only [count,ready,parts,List.length_append,List.length_cons,List.length_nil,
        Nat.add_one_ne_zero,↓reduceIte] at room ⊢
      split_ifs <;> omega

theorem load_bound (h : z.Ticket true D t c i k) :
    z.slot true D t i < z.send true D t i k ∧
    z.send true D t i k < ((z.book true D t).turn (z.sectionNo (work D t) i)).length :=
  ⟨by simp only [send,↓reduceIte]; split_ifs <;> omega,h.send_bound⟩

theorem seat_eq (h : z.Ticket b D t c i k) (g : z.Ticket b D t c i r)
    (eq : z.send b D t i k = z.send b D t i r) : k = r := by
  cases b
  · have lim := h.limit
    have lim' := g.limit
    have who := h.chosen
    have who' := g.chosen
    cases he : z.localWord <;>
      simp only [count,he,selected,Bool.not_false,Bool.true_and,Bool.false_eq_true,
        ↓reduceIte] at who who' lim lim' <;> omega
  have origin := h.blockEq.symm.trans g.blockEq
  have small (l : Nat) (e : z.extra c l = false) : l = 0 ∨ nFull c z.ready ≤ l := by
    have low := full_pos c z.ready
    have high : nFull c z.ready ≤ 2 := by rw [nFull_eq]; split <;> omega
    have := mt extra_eq.mpr (Bool.eq_false_iff.mp e)
    omega
  cases a : z.extra c k <;> cases d : z.extra c r <;>
    simp only [fromBlock,a,d,Bool.false_eq_true,↓reduceIte] at origin
  · have h₁ := small k a
    have h₂ := small r d
    have loc := h.blockEq
    simp only [fromBlock,a,Bool.false_eq_true,↓reduceIte] at loc
    simp only [send,↓reduceIte,loc] at eq
    split_ifs at eq <;> omega
  · omega
  · omega
  exact (extra_eq.mp a).2.trans (extra_eq.mp d).2.symm

end Lachesis.Backward.Main.Load.Feed.Ticket
#print axioms Lachesis.Backward.Main.Load.Feed.Ticket.load_bound
#print axioms Lachesis.Backward.Main.Load.Feed.Ticket.seat_eq
