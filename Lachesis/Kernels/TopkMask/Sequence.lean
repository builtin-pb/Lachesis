import Kernels.TopkMask.Turn
import Kernels.TopkMask.ResetTape

/-! # All rows of one thread

There is one indexed list of turns. The counters of the next turn
also name the counters at exit for the last one. No equality of
the lengths of different threads' lists is used. -/

namespace Lachesis.TopkMask
open Front

variable {S : Launches}

def assigned (t : S.Thread) (i : Nat) :=
  row S.launches[t.1].ℓ (t.2.1.val/3) i

structure Sequence (t : S.Thread) (start : Nat) where
  count : Nat
  atRow : Nat → Turn
  done : Actions
  valid : ∀ i, i < count ↔ assigned t (start+i) < rows S.launches[t.1].ℓ
  rows_ok : ∀ i < count, (atRow i).Correct t (start+i) (assigned t (start+i))
  phase : ∀ i < count, (atRow (i+1)).phase = (atRow i).nextPhase t
  meets : ∀ i < count, (atRow (i+1)).meets = (atRow i).nextMeet t
  finish : Reset.Finish t (atRow count).phase (atRow count).meets done

namespace Sequence
variable {t : S.Thread} {start : Nat}

noncomputable def part (s : Sequence t start) (i : Nat) : Actions :=
  (s.atRow i).list t (assigned t (start+i))

noncomputable def actions (s : Sequence t start) : Actions :=
  (List.range s.count).flatMap s.part ++ s.done

private def stop {phase m : Nat} {xs : Actions}
    (endRow : rows S.launches[t.1].ℓ ≤ assigned t start) (h : Reset.Finish t phase m xs) :
    Sequence t start where
  count := 0
  atRow := fun _ => ⟨phase,m,.num 0,0,[]⟩
  done := xs
  valid i := by
    have hn : assigned t start ≤ assigned t (start+i) :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_add_right start i)) _
    omega
  rows_ok := fun _ hi => (Nat.not_lt_zero _ hi).elim
  phase := fun _ hi => (Nat.not_lt_zero _ hi).elim
  meets := fun _ hi => (Nat.not_lt_zero _ hi).elim
  finish := h

private def prepend (a : Turn) (s : Sequence t (start+1))
    (live : assigned t start < rows S.launches[t.1].ℓ)
    (good : a.Correct t start (assigned t start))
    (hp : (s.atRow 0).phase = a.nextPhase t)
    (hm : (s.atRow 0).meets = a.nextMeet t) : Sequence t start where
  count := s.count+1
  atRow j := Nat.casesOn j a s.atRow
  done := s.done
  valid := by
    rintro (_|j)
    · exact iff_of_true (Nat.succ_pos _) live
    · rw [Nat.succ_lt_succ_iff, show start+j.succ = start+1+j by omega]
      exact s.valid j
  rows_ok := by
    rintro (_|j) hj
    · exact good
    · rw [show start+j.succ = start+1+j by omega]
      exact s.rows_ok j (Nat.lt_of_succ_lt_succ hj)
  phase := by
    rintro (_|j) hj
    · exact hp
    · exact s.phase j (Nat.lt_of_succ_lt_succ hj)
  meets := by
    rintro (_|j) hj
    · exact hm
    · exact s.meets j (Nat.lt_of_succ_lt_succ hj)
  finish := s.finish

private theorem prepend_actions (a : Turn) (s : Sequence t (start+1))
    (live : assigned t start < rows S.launches[t.1].ℓ)
    (good : a.Correct t start (assigned t start))
    (hp : (s.atRow 0).phase = a.nextPhase t)
    (hm : (s.atRow 0).meets = a.nextMeet t) :
    (prepend a s live good hp hm).actions = a.list t (assigned t start) ++ s.actions := by
  let b := prepend a s live good hp hm
  have eq : (fun a : Nat => b.part a.succ) = s.part := by
    funext j
    change (s.atRow j).list t (assigned t (start+j.succ)) = _
    rw [show start+j.succ = start+1+j by omega]
    rfl
  change (List.range (s.count+1)).flatMap b.part ++ s.done = _
  rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, eq, List.append_assoc]
  rfl

theorem loop_cut (H : History S) (t : S.Thread) (i phase a m : Nat)
    (left : i + a = rounds S.launches[t.1].ℓ) (o : Replies) :
    ∃ s : Sequence t i, (s.atRow 0).phase = phase ∧ (s.atRow 0).meets = m ∧
      Cut (Rounds.loop t a i phase m o) s.actions := by
  induction a generalizing i phase m o with
  | zero =>
    obtain ⟨_,hc⟩ := H.call t.1
    have endRow : rows S.launches[t.1].ℓ ≤ assigned t i := by
      by_contra! hr
      have := hc.round_of_row hr
      omega
    obtain ⟨xs,hf,hc⟩ := Reset.finish_cut t phase m o
    exact ⟨stop endRow hf,rfl,rfl,hc⟩
  | succ a ih =>
    rw [Rounds.loop]
    dsimp only
    split
    · rename_i live
      obtain ⟨z,w,hp,hm,hg,hz⟩ := Turn.body_cut t i phase (assigned t i)
        (Rounds.loop t a (i+1)) m o
      obtain ⟨s,sp,sm,h⟩ := ih (i+1) (z.nextPhase t) (z.nextMeet t) (by omega) w
      refine ⟨prepend z s live hg sp sm,hp,hm,?_⟩
      rw [prepend_actions z s live hg sp sm]
      exact hz.trans (Cut.front _ h)
    · rename_i dead
      obtain ⟨xs,hf,hc⟩ := Reset.finish_cut t phase m o
      exact ⟨stop (Nat.le_of_not_lt dead) hf,rfl,rfl,hc⟩

noncomputable def full (s : Sequence t 0) : Actions := Entry.first t ++ s.actions

theorem script_cut (H : History S) (t : S.Thread) (o : Replies) :
    ∃ s : Sequence t 0, (s.atRow 0).phase = 0 ∧ (s.atRow 0).meets = 0 ∧
      Cut (Rounds.script t 0 o) s.full := by
  obtain ⟨s,hp,hm,hs⟩ := loop_cut H t 0 0 _ 0 (Nat.zero_add _) o
  refine ⟨s,hp,hm,?_⟩
  rw [Rounds.script, Entry.start_eq]
  exact Cut.front _ hs

end Sequence
end Lachesis.TopkMask
#print axioms Lachesis.TopkMask.Sequence.script_cut
