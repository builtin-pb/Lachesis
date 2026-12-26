import Kernels.TopkMask.Clock
import Kernels.TopkMask.Counts

/-! # Numbering the barriers at the start of each row and the reset -/

namespace Lachesis.TopkMask
open Front
variable {S : Launches} {t : S.Thread} {i j : Nat}

namespace weight

theorem loads {ls : List (Option Nat × Loc)} {v : Val} (pc : Nat) :
    weight [(pc,⟨[[.acc ⟨ls,.read .weak .ret v⟩]],[]⟩)] = 0 := by
  apply quiet
  intro _ _ x h
  have hx := Lane.mem_flat h
  simp at hx
  subst x
  simp [Lane.Special]

@[simp] theorem argument (t : S.Thread) (pc j : Nat) : weight (Entry.argument t pc j) = 0 := by
  unfold Entry.argument
  split
  · exact loads _
  · rfl

@[simp] theorem first (t : S.Thread) : weight (Entry.first t) = 0 := by
  apply silent
  intro p r h
  rcases Entry.first_mem t h with ⟨_,_,rfl⟩|⟨_,_,_,rfl⟩
  all_goals
    intro _ _ x h
    have hx := Lane.mem_flat h
    simp [paramRecord] at hx
    subst x
    simp [Lane.Special]

end weight

namespace History.Trace
variable {H : History S} (T : H.Trace t)
  {e : H.E} {k : Nat} {x : Ev (Option Nat × Loc)}

theorem prefix_weight (hi : i ≤ T.seq.count) :
    weight ((List.range i).flatMap T.seq.part) = (T.seq.atRow i).meets := by
  induction i with
  | zero => exact T.meets.symm
  | succ i ih =>
    have lt : i < T.seq.count := hi
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,weight.append,
      ih lt.le,T.seq.part_eq,weight.append,weight.cons,weight.argument,
      weight.turn (T.seq.turn lt),T.seq.meets i lt]
    unfold kRecord
    rw [weight.loads,Nat.zero_add,Nat.zero_add]
    rfl

theorem work_weight (hi : i < T.seq.count) (hj : j ≤ (T.seq.atRow i).actions.length) :
    weight (T.seq.full.take (T.seq.kPos i + 1 + j)) =
      (T.seq.atRow i).meets + weight ((T.seq.atRow i).actions.take j) := by
  let a := (List.range i).flatMap T.seq.part
  let b := ((List.range (T.seq.count-(i+1))).map (i+1+·)).flatMap T.seq.part
  have eq : (List.range T.seq.count).flatMap T.seq.part = a ++ T.seq.part i ++ b := by
    have split : List.range T.seq.count = List.range (i+1) ++
        (List.range (T.seq.count-(i+1))).map (i+1+·) := by
      rw [← List.range_add, Nat.add_sub_of_le hi]
    rw [split,List.flatMap_append,List.range_succ,List.flatMap_append,List.flatMap_singleton]
  let hd := Entry.first t ++ a ++ Entry.argument t 72 3 ++
    [(78,kRecord t (assigned t i) (T.seq.atRow i).limit)]
  have he : T.seq.full = hd ++ ((T.seq.atRow i).actions ++ (b ++ T.seq.done)) := by
    simp only [Sequence.full,Sequence.actions,eq,T.seq.part_eq i,hd,List.append_assoc,
      List.cons_append,List.nil_append]
  have hl : hd.length = T.seq.kPos i + 1 := by simp [hd,Sequence.kPos,a,blockStart,Nat.add_assoc]
  have hw : weight hd = (T.seq.atRow i).meets := by
    simp only [hd,weight.append,weight.first,weight.argument,kRecord,weight.loads,
      Nat.zero_add,Nat.add_zero]
    exact T.prefix_weight hi.le
  rw [he,←hl,weight.before,hw,List.take_append_of_le_length hj]

theorem exit_weight (j : Nat) :
    weight (T.seq.full.take (T.seq.endPos + j)) =
      (T.seq.atRow T.seq.count).meets + weight (T.seq.done.take j) := by
  rw [Sequence.full,Sequence.actions,← List.append_assoc]
  unfold Sequence.endPos blockStart
  rw [←List.length_append,weight.before,weight.append,weight.first,Nat.zero_add,
    T.prefix_weight le_rfl]

end History.Trace
end Lachesis.TopkMask
#print axioms Lachesis.TopkMask.History.Trace.work_weight
