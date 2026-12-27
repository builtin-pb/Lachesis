import Kernels.MoeDispatch.Combine.Replay
import Kernels.MoeDispatch.Bar.Path

/-! # Shared memory crosses the second barrier

There is just one earlier CTA barrier at any publication. Even in
a partial execution, reaching a load means every thread in this CTA
has already published its part. -/

namespace Lachesis.Dispatch.Combine
open Front Lachesis.Flow Warp
open AllReduce.Meet (advance)

variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {ok : Record → Prop} {P : H.Prefix t ok} {a : Routes} {i j k : Nat}

theorem initial_lt_rows (t : S.Thread) (a : Routes) :
    barStep (S:=S) t < rowsStep (S:=S) t a := by
  unfold rowsStep mergeAt endWarp publishStart countDone countStart afterIndex
  split_ifs <;> omega

theorem vote_lt_rows (t : S.Thread) (a : Routes) (warp : t.2.2.val < 32) :
    voteStep (S:=S) t < rowsStep (S:=S) t a := by
  unfold rowsStep voteStep mergeAt
  rw [ite_eq_left warp]
  unfold endWarp publishStart countDone countStart
  split_ifs <;> omega

namespace Plan
variable (p : Plan P a)

private theorem strict {l : Location} {o : Offer} {ins : Offers}
    (on_ : MeetR (P.recd i) l o ins) (lt : i < j) (last : j ≤ endStep (S:=S) t C a)
    (p : Plan P a) : (P.state i).meets < (P.state j).meets := by
  have live (x : Nat) (hx : x < j) := ((p.front.join p.back).path.at_step (Nat.zero_le x) (hx.trans_le last)).1
  have low := Meet.bound (P:=P) (fun x _ h => live x h) (show i+1 ≤ j from lt)
  rw [Meet.increment (live _ lt) on_] at low
  exact low

theorem before_rows (hn : active (S:=S) t C) (cut : i < P.cut)
    (lt : i < rowsStep (S:=S) t a) (arr : H.barAt t i) (p : Plan P a) :
    i = barStep (S:=S) t := by
  obtain ⟨pc,m,v,rec⟩ := arr
  have eq : P.recd i = barrier (S:=S) t m pc v :=
    Option.some.inj ((P.agree i cut).symm.trans rec)
  have off : MeetR (P.recd i) ((S.prog.env t).meet full m) ⟨pc,0⟩ v.ins := by
    rw [eq]; exact ⟨0,0,rfl⟩
  have hi := cut.trans_le p.last
  have low := p.strict off lt (p.second hn).1.le
  have live x hx := ((p.front.join p.back).path.at_step (Nat.zero_le x) hx).1
  have last : Meet.Slot sites P (rowMeet t.2.2.val) (rowsStep (S:=S) t a) := by
    refine Meet.barrier_slot (p.second hn).2 ?_
    unfold rowMeet sites
    split <;> simp; omega
  rw [last.number (live _ (p.second hn).1)] at low
  by_cases init : (P.state i).meets = 0
  · rcases lt_trichotomy i (barStep (S:=S) t) with h|h|h
    · exact (Nat.not_lt_zero _ (Meet.below p.front h off)).elim
    · exact h
    have first : Meet.Slot sites P 0 (barStep (S:=S) t) := Meet.barrier_slot p.initial rfl
    obtain ⟨_,_,a⟩ := first.offered
    have := p.strict a h hi.le
    omega
  have warp : t.2.2.val < 32 := by unfold rowMeet at low; split at low <;> omega
  have one : (P.state i).meets = 1 := by rw [rowMeet,ite_eq_left warp] at low; omega
  obtain ⟨before,vote⟩ := p.voted hn warp
  have voted : MeetR (P.recd (voteStep (S:=S) t)) ((S.prog.env t).meet full 1)
      ⟨Site.combineVote,ind (a.active t.2.2.val)⟩ p.data.vote.ins := by
    rw [vote]; exact ⟨0,0,rfl⟩
  obtain ⟨_,loc,_⟩ := advance (P.toTrack.next _ (live _ before)) voted
  have meet : (P.state (voteStep (S:=S) t)).meets = 1 := by
    simp only [History.meet,Prod.mk.injEq,Loc.meet.injEq] at loc
    omega
  rcases lt_trichotomy i (voteStep (S:=S) t) with lt|rfl|gt
  · have := p.strict off lt before.le; omega
  · rw [eq] at vote
    have no : (4:Nat) = 2 := congrArg (fun r => r.own.length) vote
    contradiction
  · have := p.strict voted gt hi.le; omega

theorem initial_zero (p : Plan P a) (cut : barStep (S:=S) t < P.cut) :
    H.barIndex t (barStep (S:=S) t) = 0 := by
  by_contra! bad
  obtain ⟨k,lt,⟨pc,m,v,hr⟩,_⟩ := H.barIndex_before t (Nat.pos_of_ne_zero bad)
  have eq : P.recd k = barrier (S:=S) t m pc v :=
    Option.some.inj ((P.agree k (lt.trans cut)).symm.trans hr)
  have on_ : MeetR (P.recd k) ((S.prog.env t).meet full m) ⟨pc,0⟩ v.ins := by
    rw [eq]; exact ⟨0,0,rfl⟩
  exact (Nat.not_lt_zero _ (Meet.below p.front lt on_)).elim

theorem after_rows (p : Plan P a) (hn : active (S:=S) t C)
    (cut : rowsStep (S:=S) t a < P.cut)
    (late : rowsStep (S:=S) t a < i) : 1 < H.barIndex t i := by
  have lt := initial_lt_rows (S:=S) t a
  have first : H.barAt t (barStep (S:=S) t) :=
    ⟨Site.combineBar,0,p.data.initial,(P.agree _ (lt.trans cut)).trans (congrArg some p.initial)⟩
  have second : H.barAt t (rowsStep (S:=S) t a) :=
    ⟨Site.combineRows,rowMeet t.2.2.val,p.data.rows,(P.agree _ cut).trans (congrArg some (p.second hn).2)⟩
  have := H.barIndex_lt t first lt
  have := H.barIndex_lt t second late
  omega

end Plan
end Lachesis.Dispatch.Combine
#print axioms Lachesis.Dispatch.Combine.Plan.before_rows
