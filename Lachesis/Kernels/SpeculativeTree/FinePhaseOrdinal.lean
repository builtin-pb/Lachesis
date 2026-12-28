import Kernels.SpeculativeTree.FinePhaseOrder
import Kernels.SpeculativeTree.FinePhaseCount
import Kernels.SpeculativeTree.Bar

/-! # The phase of any record in the agreed prefix -/

namespace Lachesis.SpeculativeTree.Fine.Follow
open Front Warp
variable {S : Launches} {n : Nat} {calls : Nat → Batch}
  {H : History S programs n calls} {t : S.Thread} {i j m pc : Nat} {v : Told}
  (Q : Follow H t)

theorem increasing (hij : i ≤ j) (hj : j ≤ (Q.d.plan (calls (t.1.val/3)) t).count) :
    (Q.lane.state i).meets ≤ (Q.lane.state j).meets :=
  Meet.bound (T:=Q.lane.toTrack)
    (fun k _ h => (Q.walk.path.at_step (Nat.zero_le k) (h.trans_le hj)).1) hij

theorem meeting_of_jump (hi : i < (Q.d.plan (calls (t.1.val/3)) t).count)
    (jump : (Q.lane.state i).meets < (Q.lane.state (i+1)).meets) :
    ∃ l o a, MeetR (Q.lane.recd i) l o a := by
  have hm := jump.trans_le (Q.increasing hi le_rfl)
  rw [Q.walk.here.mt] at hm
  obtain ⟨j,s⟩ := coverage Q.fit hm
  obtain ⟨a,v⟩ := Q.offered s
  have eq := Q.number s
  rcases lt_trichotomy i j with h|rfl|h
  · exact (jump.not_ge ((Q.increasing h s.lt.le).trans_eq eq)).elim
  · exact ⟨_,_,_,v⟩
  have ge := Q.increasing h hi.le
  rw [Meet.increment (Q.walk.path.at_step (Nat.zero_le _) s.lt).1 v,eq] at ge
  omega

theorem arrives (hi : i < Q.lane.cut)
    (hb : (H.runs t)[i]? = some (Dispatch.Bar.arrival (S.prog.env t) pc m v)) :
    MeetR (Q.lane.recd i) ((S.prog.env t).meet full m) ⟨pc,0⟩ v.ins := by
  rw [Option.some.inj ((Q.lane.agree i hi).symm.trans hb)]
  exact ⟨0,0,rfl⟩

theorem barrier (hi : i < Q.lane.cut)
    {l o a} (h : MeetR (Q.lane.recd i) l o a) :
    H.barAt t i ↔ sends (calls (t.1.val/3)) t.2.1.val (t.2.2.val/32)
      (Q.lane.state i).meets = none := by
  obtain ⟨y,e⟩ := Q.atSlot (Q.scheduled (hi.trans_le Q.lane.before) h).2
  cases hv : sends (calls (t.1.val/3)) t.2.1.val (t.2.2.val/32) (Q.lane.state i).meets with
  | none =>
    rw [hv] at e
    exact ⟨fun _ => rfl,fun _ => ⟨_,_,y,by rw [Q.lane.agree i hi,e]; rfl⟩⟩
  | some f =>
    rw [hv] at e
    constructor
    · rintro ⟨pc,m,v,hr⟩
      rw [Q.lane.agree i hi,e] at hr
      have len := congrArg (fun r : Record => r.own.length) (Option.some.inj hr)
      exact (show (2:Nat) ≠ 4 by decide).elim len
    · exact fun h => nomatch h

theorem phase (hi : i ≤ Q.lane.cut) :
    H.barIndex t i = countBars (calls (t.1.val/3)) t.2.1.val (t.2.2.val/32)
      (Q.lane.state i).meets := by
  induction i with
  | zero =>
    rw [History.barIndex,Q.lane.start]
    change 0 = countBars _ _ _ 0
    simp [countBars]
  | succ i ih =>
    rw [History.barIndex,ih (Nat.le_of_succ_le hi)]
    have h := hi.trans Q.lane.before
    rcases (Q.increasing (Nat.le_succ i) h).lt_or_eq with jump|eq
    · obtain ⟨l,o,a,v⟩ := Q.meeting_of_jump h jump
      have plus := Meet.increment (Q.walk.path.at_step (Nat.zero_le i) h).1 v
      rw [plus,count_step]
      have iff := Q.barrier hi v
      cases hs : sends (calls (t.1.val/3)) t.2.1.val (t.2.2.val/32) (Q.lane.state i).meets <;>
        simp [iff,hs]
    · have no : ¬H.barAt t i := by
        rintro ⟨pc,m,v,hb⟩
        have plus := Meet.increment (Q.lane.running i hi) (Q.arrives hi hb)
        exact (Nat.ne_of_lt (Nat.lt_succ_self _)) (eq.trans plus)
      rw [ite_eq_right no,eq,add_zero]

theorem barrierPC (_ht : t.1.val%3 = 2) (hi : i < Q.lane.cut)
    (hb : (H.runs t)[i]? = some (Dispatch.Bar.arrival (S.prog.env t) pc m v)) :
    pc = barrierSite (calls (t.1.val/3)) t.2.1.val (H.barIndex t i) := by
  have h := Q.arrives hi hb
  have hl := hi.trans_le Q.lane.before
  have eq := (Q.describes hl h).2
  rw [Q.phase hi.le,←site_of_bar (Q.scheduled hl h).1 ((Q.barrier hi h).mp ⟨pc,m,v,hb⟩)]
  exact congrArg Offer.site eq

end Lachesis.SpeculativeTree.Fine.Follow
