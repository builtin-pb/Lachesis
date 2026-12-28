import Kernels.FA4Backward.Main.ComputeRun
import Kernels.FA4Backward.Main.FinalTrace

/-! # A transfer's place in a completed script

Locate the turn by the length of the preceding actions, including
the delayed notice at +96 when it exists. The same position map covers
all columns in both halves. In particular, repeated equal words in
different iterations do not identify their issuing records. -/

namespace Lachesis.Backward.Main.Compute
open Front Setup Script

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

variable {S : Launches} {D : Setup S} {t : S.Thread} {r : Transfer}
  {i k m n : Nat} {l log rs : List Record}

theorem Transfer.append (r : Transfer) (t : S.Thread) (i m : Nat) (l : List Record) :
    (r.records t i m l).reverse = l.reverse ++ (r.records t i m []).reverse := by
  have eq : r.records t i m l = r.records t i m [] ++ l := by
    simp only [Transfer.records,High.records,log2654,log2505,Low.records,Delta.start,
      Scores.records,Prob.records,readLog]
    split_ifs <;> simp only [List.append_assoc,List.append_nil,List.cons_append]
  rw [eq,List.reverse_append]

theorem Transfer.Valid.size (h : r.Valid D t i) (m : Nat) :
    (r.records t i m []).reverse.length = (iteration D t i).length := by
  obtain ⟨⟨ha,hb,_,_,hc⟩,⟨hd,_,_⟩,_,he,hf⟩ := h
  rcases Nat.mod_two_eq_zero_or_one (block t) with parity|parity <;>
    simp [Transfer.records,High.records,log2654,log2505,Low.records,Delta.start,
      Scores.records,Prob.records,readLog,iteration,lowActs,highActs,a2505,a2654,gate,
      probabilities,probActs,Stats.records,Stats.actions,stores,writes,parity,
      a1735,a2392,a2500,a2544,a2652,reuse,ha,hb,hc,hd,he,hf]

private theorem iteration_succ (D : Setup S) (t : S.Thread) (i : Nat) :
    iterations D t 0 (i+1) = iterations D t 0 i ++ iteration D t i := by
  simp only [iterations,← List.range_eq_range',List.range_succ,List.flatMap_append,
    List.flatMap_cons,List.flatMap_nil,List.append_nil]

theorem Collected.entries (h : Collected D t k m log) :
    ∃ b, log.reverse.length = b+(iterations D t 0 k).length ∧
      ∀ i < k, ∃ (r : Transfer) (w : Nat), r.Valid D t i ∧
        ∀ j z, (r.records t i w []).reverse[j]? = some z →
          log.reverse[b+(iterations D t 0 i).length+j]? = some z := by
  induction h with
  | initial l => exact ⟨l.reverse.length,by simp [iterations],fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | @more i m l prev r valid ih =>
    obtain ⟨b,len,prior⟩ := ih
    rw [r.append]
    refine ⟨b,?_,?_⟩
    · rw [List.length_append,iteration_succ,List.length_append,len,valid.size,Nat.add_assoc]
    intro a ha
    rcases (Nat.le_of_lt_succ ha).lt_or_eq with lt|rfl
    · obtain ⟨s,w,ok,pos⟩ := prior a lt
      refine ⟨s,w,ok,fun j z hit => ?_⟩
      have old := pos j z hit
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp old).1,old]
    refine ⟨r,m,valid,fun j z hit => ?_⟩
    rw [← len,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,hit]

theorem finish.entries (h : finish D t log) {acts : S.Thread → List Act}
    {done : S.Thread → List Record → Prop} {front : List Act} {pos : Nat → Nat}
    (index : (schedule acts done t).Positions t n rs (front ++ program D t) log.reverse pos)
    (hi : i < work D t) :
    ∃ (r : Transfer) (w : Nat), r.Valid D t i ∧
      ∀ j z, (r.records t i w []).reverse[j]? = some z →
        rs[pos (front.length+(before t).length+(iterations D t 0 i).length+j)]? = some z := by
  obtain ⟨m,l,tail,seen,tr,rfl⟩ := h
  obtain ⟨a,len,turns⟩ := seen.entries
  obtain ⟨r,w,ok,found⟩ := turns i hi
  have sz := index.size
  simp only [program,Final.program,List.reverse_cons,List.reverse_append,List.reverse_reverse,
    List.length_append,List.length_cons,List.length_nil,len,tr.size] at sz
  have pre : front.length+(before t).length = a := by omega
  refine ⟨r,w,ok,fun j z hit => index.lookup ?_⟩
  have eq := found j z hit
  rw [pre,List.reverse_cons,List.reverse_append,List.reverse_reverse,List.append_assoc,
    List.getElem?_append_left (List.getElem?_eq_some_iff.mp eq).1,eq]

end Lachesis.Backward.Main.Compute
#print axioms Lachesis.Backward.Main.Compute.finish.entries
