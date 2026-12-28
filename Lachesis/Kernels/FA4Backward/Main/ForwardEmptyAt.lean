import Kernels.FA4Backward.Main.ForwardEarlyAt
import Kernels.FA4Backward.Main.LoadReadIssue

/-! # Every tensor return, including the last Qᵗ -/

namespace Lachesis.Backward.Main.Forward
open Front Setup Script Named Load

set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

variable {S : Launches} {D : Setup S} {σ : Stall S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {i j n k m r p c : Nat} {b : Bool}

open Main.Issuer Load.Feed

private theorem first_q (el : lane t = leader D t) :
    (warm D t)[Load.Feed.q.sendBack D t 0]? = some (.commitBoth t 8) := by
  unfold warm
  iterate 7 apply prior_get
  refine getReport el ?_
  simp only [sendBack,sendQ,↓reduceIte,List.length_append,List.length_cons,List.length_nil]
  omega

private theorem next_q (el : lane t = leader D t) (i : Nat) :
    (turn D t i)[sendQ D t (i+1)]? = some (.commitBoth t 8) := by
  unfold turn a1114
  iterate 7 apply prior_get
  refine getReport el ?_
  simp only [sendQ,Nat.succ_ne_zero,↓reduceIte,List.length_append,List.length_cons,List.length_nil]
  omega

private theorem next_qt (el : lane t = leader D t) (i : Nat) :
    (turn D t i)[(a1114 D t i).length-1]? = some (.commitBoth t 312) := by
  unfold turn a1114
  iterate 2 apply prior_get
  refine getReport el ?_
  simp only [List.length_append,Pulse.reportWidth el]
  omega

private theorem qtHit (el : lane t = leader D t) (hi : i < work D t) :
    (emitEnd D false (i+1) t)[Load.Feed.qt.sendBack D t i]? =
      some (.commitBoth t 312) := by
  change (issuedPage D t (i+1))[_]? = _
  simp only [issuedPage,sendBack]
  split
  · exact next_qt el i
  rw [show work D t-1 = i by omega]
  unfold sentLast earlyLast
  iterate 9 apply prior_get
  refine getReport el ?_
  simp only [List.length_append,List.length_cons,List.length_nil]

private theorem mail_q (el : lane t = leader D t) (hi : i < work D t) :
    (emitEnd D false i t)[Load.Feed.q.sendBack D t i]? = some (.commitBoth t 8) := by
  cases i with
  | zero =>
    change (warm D t ++ [waitAt t 320 0])[_]? = _
    exact prior_get (first_q el)
  | succ i =>
    change (issuedPage D t (i+1))[_]? = _
    simp only [issuedPage,ite_eq_left (show i < work D t-1 by omega),
      sendBack,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel]
    exact next_q el i

private theorem mail_g (el : lane t = leader D t) (hi : i < work D t) :
    (emitEnd D false i t)[Load.Feed.g.sendBack D t i]? = some (.commitBoth t 24) := by
  cases i with
  | zero =>
    change (warm D t ++ [waitAt t 320 0])[(warm D t).length-1]? = _
    apply prior_get
    unfold warm
    refine getReport el ?_
    simp only [List.length_append,Pulse.reportWidth el]
    omega
  | succ i =>
    change (issuedPage D t (i+1))[(turn D t i).length-1]? = _
    simp only [issuedPage,ite_eq_left (show i < work D t-1 by omega)]
    unfold turn a1398
    rw [← List.append_assoc]
    refine getReport el ?_
    simp only [List.length_append,Pulse.reportWidth el]
    omega

theorem Clock.refund {z : Load.Feed} (h : Active D t) (hi : i < work D t)
    (tile : z.localWord = false) (ne : z ≠ .kt)
    (ctx : Clock σ D pos (due (z.ready+8) i (block t))) :
    (plan D σ.H pos).Full Word.mode (.mb (block t) (z.ready+8)) i := by
  obtain ⟨u,hu,hw,el,dst,we⟩ := even_sender h
  have live := hi.trans_eq we.symm
  have kind : z = .q ∨ z = .g ∨ z = .qt := by cases z <;> first | contradiction | simp
  have time : due (z.ready+8) i (block t) = 8*z.sectionNo (work D u) i+4 := by
    rcases kind with rfl|rfl|rfl <;> simp [sectionNo,Load.Feed.ready,due,min_eq_left (show i+1 ≤ work D u from live)]
  have le : z.sectionNo (work D u) i ≤ work D u := by
    unfold sectionNo
    split <;> omega
  have atR : (emitEnd D false (z.sectionNo (work D u) i) u)[z.sendBack D u i]? =
      some (.commitBoth u (z.ready+8)) := by
    rcases kind with rfl|rfl|rfl
    · exact mail_q el live
    · exact mail_g el live
    simp only [sectionNo,↓reduceIte,min_eq_left (show i+1 ≤ work D u from live)]
    exact qtHit el live
  rw [time] at ctx
  have cut := ctx.emit (b:=false) hu hw le
  obtain ⟨atJ,paid⟩ := slice (emit_path D hw le false) cut atR
    (n:=z.sendAt false D u i 0) (by simp [Load.Feed.sendAt,pageStart,Load.Feed.book,tile,hw.2,Load.Feed.send])
  intro k hk
  have one : k < 1 := by rcases kind with rfl|rfl|rfl <;> exact hk
  obtain rfl : k = 0 := by omega
  have rank : block t%2 < 2 := by omega
  have tick := multicast_ticket hu hw.1 hw.2 el live tile ne rank
  obtain ⟨_,o,a,hr,own,sig⟩ := bothRanks ctx.before hu
    (crossed ctx.before ctx.emb hu paid) atJ rank
  rw [dst]
  exact ⟨a,.inl (tick.multicast tile rfl hr own sig)⟩

end Lachesis.Backward.Main.Forward
#print axioms Lachesis.Backward.Main.Forward.Clock.refund
