import Kernels.SpeculativeTree.ChunkCompare
import Kernels.SpeculativeTree.ChunkPlan
import Kernels.SpeculativeTree.Bar

/-! # The five CTA phases in the issued prefix -/
namespace Lachesis.SpeculativeTree.Chunk
open Front Warp
variable {S : Launches} {n : Nat} {calls : Nat → Batch}
  {H : History S programs n calls} {t : S.Thread} {m i k j : Nat}

def phaseAt (x : Batch) (t : S.Thread) (i : Nat) :=
  if i ≤ meetAt x t 5 then 0
  else if i ≤ meetAt x t 6 then 1
  else if i ≤ meetAt x t 12 then 2
  else if i ≤ meetAt x t 13 then 3
  else if i ≤ meetAt x t 15 then 4 else 5

def barrierAt (x : Batch) (t : S.Thread) (i : Nat) : Prop :=
  i = meetAt x t 5 ∨ i = meetAt x t 6 ∨ i = meetAt x t 12 ∨ i = meetAt x t 13 ∨ i = meetAt x t 15

open Classical in
theorem phase_step (x : Batch) (t : S.Thread) (i : Nat) :
    phaseAt x t (i+1) = phaseAt x t i + if barrierAt x t i then 1 else 0 := by
  have order : meetAt x t 5 < meetAt x t 6 ∧ meetAt x t 6 < meetAt x t 12 ∧
      meetAt x t 12 < meetAt x t 13 ∧ meetAt x t 13 < meetAt x t 15 := by
    simp [meetAt,at150,at179,at222,at231]
    omega
  unfold phaseAt barrierAt
  split_ifs <;> omega

namespace Plan
variable (Q : Plan H t)
include Q

theorem offer (hm : m < 16) :
    let x := calls (t.1.val/3)
    ((Q.lane.recd (meetAt x t m)).own[0]?).bind (·[0]?) =
      some (.meet ((S.prog.env t).meet full m) ⟨site m,Q.d.offer m⟩ (Q.d.told m).ins) := by
  intro x
  rw [(Q.meet_at hm).2,Trace.meetRecord]
  split
  next hb => rw [Trace.offer,ite_eq_left hb]; rfl
  · rfl

theorem hit {a : Offer} {b : Offers}
    (hi : i < Q.lane.cut)
    (ho : ownAt H.runs t i k j = some (.meet ((S.prog.env t).meet full m) a b)) :
    m < 16 ∧ i = meetAt (calls (t.1.val/3)) t m := by
  rw [ownAt,Q.lane.agree i hi] at ho
  have off : MeetR (Q.lane.recd i) ((S.prog.env t).meet full m) a b := ⟨k,j,ho⟩
  have lt := hi.trans_le (Meet.upper Q.walk)
  have hm : m < 16 := by
    rw [← Meet.ordinal Q.walk lt off]
    exact Meet.below Q.walk lt off
  exact ⟨hm, Meet.equal Q.walk lt off (Q.meet_at hm).1
    (b:=full) (p:=⟨site m,Q.d.offer m⟩) (y:=(Q.d.told m).ins) ⟨0,0,Q.offer hm⟩⟩

theorem barrier (hi : i < Q.lane.cut) :
    H.barAt t i ↔ barrierAt (calls (t.1.val/3)) t i := by
  constructor
  · rintro ⟨pc,m,v,hr⟩
    have ho : ownAt H.runs t i 0 0 =
        some (.meet ((S.prog.env t).meet full m) ⟨pc,0⟩ v.ins) := by rw [ownAt,hr]; rfl
    obtain ⟨hm,eq⟩ := Q.hit hi ho
    have same := Option.some.inj ((Q.lane.agree _ hi).symm.trans hr)
    rw [eq,(Q.meet_at hm).2,Trace.meetRecord] at same
    split at same
    next hb =>
      unfold barrierAt
      interval_cases m <;> first | (cases hb; done) | tauto
    · have len := congrArg (fun r : Record => r.own.length) same
      exact (show (2:Nat) ≠ 4 by decide).elim len
  intro h
  obtain ⟨m,hm,hb,eq⟩ : ∃ m < 16, isBar m ∧ i = meetAt (calls (t.1.val/3)) t m := by
    rcases h with h|h|h|h|h
    · exact ⟨5,by decide,rfl,h⟩
    · exact ⟨6,by decide,rfl,h⟩
    · exact ⟨12,by decide,rfl,h⟩
    · exact ⟨13,by decide,rfl,h⟩
    · exact ⟨15,by decide,rfl,h⟩
  refine ⟨site m,m,Q.d.told m,?_⟩
  rw [Q.lane.agree i hi,eq,(Q.meet_at hm).2,Trace.meetRecord,ite_eq_left hb]
  rfl

theorem phase (hi : i ≤ Q.lane.cut) :
    H.barIndex t i = phaseAt (calls (t.1.val/3)) t i := by
  induction i with
  | zero => simp [History.barIndex,phaseAt]
  | succ i ih =>
    rw [History.barIndex,phase_step,ih (Nat.le_of_succ_le hi)]
    split
    next h => rw [ite_eq_left ((Q.barrier hi).mp h)]
    next h => rw [ite_eq_right (mt (Q.barrier hi).mpr h)]

end Plan
end Lachesis.SpeculativeTree.Chunk
#print axioms Lachesis.SpeculativeTree.Chunk.Plan.phase
