import Kernels.SpeculativeTree.FineStallSchedule

/-! # Counting CTA barriers up to an observed offer or exit -/

namespace Lachesis.SpeculativeTree.Stall.Schedule
open Front Warp
variable {S : Launches} {n : Nat} {calls : Nat → Batch}
  {H : History S programs n calls} {t : S.Thread}
  {i j m k N last cut : Nat} {r : Record} {f : Nat → Bool}
  {allow : Record → Prop} {T : Track (S.prog.env t) allow}
  (q : Schedule H t T N last cut f)

include q
theorem jump (hi : i < last) (lt : (T.state i).meets < (T.state (i+1)).meets) :
    EventAt (S:=S) t (T.state i).meets (f (T.state i).meets) (T.recd i) ∧
      (T.state (i+1)).meets = (T.state i).meets+1 := by
  obtain ⟨_,w⟩ := q.route
  obtain ⟨j,hj,a⟩ := q.past hi lt
  obtain ⟨_,_,v⟩ := a.offer
  have add := Meet.increment (T:=T) (w.path.at_step (Nat.zero_le _) (hj.trans_le hi)).1 v
  have same : j = i := by
    by_contra ne
    have h := q.inc (show j+1 ≤ i by omega) hi.le
    rw [add,Meet.ordinal w (hj.trans_le hi) v] at h
    omega
  subst j
  exact ⟨a,add⟩

theorem count (hi : i ≤ cut) : H.barIndex t i = ticks f (T.state i).meets := by
  induction i with
  | zero => rw [q.start,History.barIndex,ticks]
  | succ i ih =>
    rw [History.barIndex,ih (Nat.le_of_succ_le hi)]
    have h := hi.trans q.le
    rcases (q.inc (Nat.le_succ i) h).lt_or_eq with jump|eq
    · obtain ⟨a,add⟩ := q.jump h jump
      have iff := a.barrier (q.agree i hi)
      rw [add,ticks]
      simp only [iff]
      cases f (T.state i).meets <;> simp
    · have no : ¬ H.barAt t i := by
        rintro ⟨pc,m,v,hb⟩
        obtain ⟨_,w⟩ := q.route
        have record := Option.some.inj ((q.agree i hi).symm.trans hb)
        have off : MeetR (T.recd i) ((S.prog.env t).meet full m) ⟨pc,0⟩ v.ins :=
          by rw [record]; exact ⟨0,0,rfl⟩
        have add := Meet.increment (T:=T) (w.path.at_step (Nat.zero_le _) h).1 off
        exact (Nat.ne_of_lt (Nat.lt_succ_self _)) (eq.trans add)
      rw [ite_eq_right no,eq,add_zero]

open private direct kind from Kernels.SpeculativeTree.Exit in
theorem exit (hi : i < cut) (hr : (H.runs t)[i]? = some ⟨[[.exit]],[]⟩) :
    (T.state i).meets = N := by
  have record := Option.some.inj ((q.agree i hi).symm.trans hr)
  obtain ⟨_,w⟩ := q.route
  have bound := hi.trans_le q.le
  have step := T.next i (w.path.at_step (Nat.zero_le _) bound).1
  obtain ⟨hn,hu⟩ := direct H t
  rcases kind hn hu step with common|⟨_,dead⟩
  · rw [record] at common
    exact ((by decide : true ≠ false) (common _ List.mem_cons_self _ List.mem_cons_self)).elim
  have end' : i+1 = last := by
    apply (show i+1 ≤ last from bound).eq_or_lt.resolve_right
    exact fun lt => (w.path.at_step (Nat.zero_le _) lt).1 dead
  rcases (q.inc (Nat.le_succ i) bound).lt_or_eq with lt|eq
  · obtain ⟨s,_⟩ := q.jump bound lt
    rw [record] at s
    unfold EventAt at s
    split at s
    · obtain ⟨_,_,eq⟩ := s
      cases eq
    obtain ⟨_,_,_,eq⟩ := s
    cases eq
  rw [eq,Nat.succ_eq_add_one,end',w.here.mt]

end Lachesis.SpeculativeTree.Stall.Schedule
