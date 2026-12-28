import Kernels.MoeDispatch.Combine.Replay
import Kernels.MoeDispatch.Bar.Path
import Kernels.MoeDispatch.Meet.Compare

/-! # The sole CTA barrier

Any earlier meeting must be the ballot in warp one. Every shared
publication thus belongs to barrier ordinal zero. -/

namespace Lachesis.Dispatch.Combine
open Front Lachesis.Flow Warp

variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {ok : Record → Prop} {P : H.Prefix t ok} {a : Routes} {i j k : Nat}

theorem check_lt_rows (t : S.Thread) (a : Routes) :
    checkStep (S:=S) t < rowsStep (S:=S) t a := by
  unfold rowsStep mergeAt endWarp publishStart countDone countStart afterIndex
  split_ifs <;> omega

theorem vote_lt_rows (t : S.Thread) (a : Routes) (warp : t.2.2.val/32 = 1) :
    voteStep (S:=S) t < rowsStep (S:=S) t a := by
  unfold rowsStep voteStep mergeAt
  rw [ite_eq_left warp]
  unfold endWarp publishStart countDone countStart
  split_ifs <;> omega

namespace Plan
variable (p : Plan P a)

theorem before_rows (hn : active (S:=S) t C) (cut : i < P.cut)
    (lt : i < rowsStep (S:=S) t a) (p : Plan P a) : ¬H.barAt t i := by
  rintro ⟨pc,m,v,rec⟩
  have eq : P.recd i = barrier (S:=S) t m pc v :=
    Option.some.inj ((P.agree i cut).symm.trans rec)
  have off : MeetR (P.recd i) ((S.prog.env t).meet full m) ⟨pc,0⟩ v.ins := by
    rw [eq]; exact ⟨0,0,rfl⟩
  have row : MeetR (P.recd (rowsStep (S:=S) t a))
      ((S.prog.env t).meet full (rowMeet t.2.2.val)) ⟨Site.combineRows,0⟩ p.data.rows.ins := by
    rw [(p.rows hn).2]; exact ⟨0,0,rfl⟩
  have path := p.front.join p.back
  have hi := cut.trans_le p.last
  have low := Meet.earlier path hi off (p.rows hn).1 row lt
  have warp : t.2.2.val/32 = 1 := by unfold rowMeet at low; split at low <;> omega
  rw [rowMeet,ite_eq_left warp] at low
  obtain rfl : m = 0 := by omega
  obtain ⟨before,vote⟩ := p.voted hn warp
  have voted : MeetR (P.recd (voteStep (S:=S) t)) ((S.prog.env t).meet full 0)
      ⟨Site.combineVote,ind (a.active (t.2.2.val%32))⟩ p.data.vote.ins := by
    rw [vote]; exact ⟨0,0,rfl⟩
  obtain rfl := Meet.equal path hi off before voted
  rw [eq] at vote
  have no : (4:Nat) = 2 := congrArg (fun r => r.own.length) vote
  contradiction

theorem row_ordinal (p : Plan P a) (hn : active (S:=S) t C)
    (cut : rowsStep (S:=S) t a < P.cut) :
    H.barIndex t (rowsStep (S:=S) t a) = 0 := by
  by_contra! bad
  obtain ⟨i,hi,arr,_⟩ := H.barIndex_before t (Nat.pos_of_ne_zero bad)
  exact p.before_rows hn (hi.trans cut) hi arr

end Plan
end Lachesis.Dispatch.Combine
#print axioms Lachesis.Dispatch.Combine.Plan.before_rows
