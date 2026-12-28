import Kernels.SpeculativeTree.ChunkEvents

/-! # Locating every chunk action in its thread -/
namespace Lachesis.SpeculativeTree.Chunk.Trace
open Front
variable {S : Launches} {x : Batch} {t : S.Thread} {d : Trace} {j : Nat} {r : Record}

private theorem meet_group {lo n : Nat} :
    (j,r) ∈ d.meets x t lo n ↔ ∃ m, lo ≤ m ∧ m < lo+n ∧
      j = meetAt x t m ∧ r = d.meetRecord (S:=S) t m := by
  simp only [meets,List.mem_map,List.mem_range'_1,Prod.mk.injEq]
  exact exists_congr fun _ => by tauto

private theorem share_group {s : Nat} :
    (j,r) ∈ d.share x t s ↔ t.2.2.val%32 = 0 ∧ j = storeAt x t s ∧
      r = stored (S:=S) t (d.subtotal s) := by
  unfold share
  split <;> simp_all

private theorem read_group {s : Nat} :
    (j,r) ∈ d.reads x t s ↔ t.2.2.val = 0 ∧ ∃ g < 9,
      j = readAt x t s g ∧ r = fetched (S:=S) t g ((d.collect s).read g) := by
  unfold reads
  split
  next he =>
    simp only [he,true_and,List.mem_map,List.mem_range,Prod.mk.injEq]
    exact exists_congr fun _ => by tauto
  next he => simp [he]

private theorem outputs_group :
    (j,r) ∈ d.outputs x t ↔ t.2.2.val = 0 ∧ ∃ s < 3,
      j = outputAt x t s ∧ r = output (S:=S) x t s (d.result s) := by
  unfold outputs
  split
  next he =>
    simp only [he,true_and,List.mem_map,List.mem_range,Prod.mk.injEq]
    exact exists_congr fun _ => by tauto
  next he => simp [he]

private theorem group_join (p : Nat → Prop) (l a b : Nat) :
    ((∃ m, l ≤ m ∧ m < l+a ∧ p m) ∨ (∃ m, l+a ≤ m ∧ m < l+a+b ∧ p m)) ↔
    ∃ m, l ≤ m ∧ m < l+(a+b) ∧ p m := by
  constructor
  · rintro (⟨m,h,k,hp⟩|⟨m,h,k,hp⟩) <;> exact ⟨m,by omega,by omega,hp⟩
  · rintro ⟨m,h,k,hp⟩
    rcases lt_or_ge m (l+a) with hm|hm
    · exact .inl ⟨m,h,hm,hp⟩
    · exact .inr ⟨m,hm,by omega,hp⟩

private theorem three (p : Nat → Prop) : (∃ s < 3, p s) ↔ p 0 ∨ p 1 ∨ p 2 := by
  constructor
  · rintro ⟨s,h,hp⟩
    interval_cases s <;> tauto
  · rintro (h|h|h)
    · exact ⟨0,by decide,h⟩
    · exact ⟨1,by decide,h⟩
    · exact ⟨2,by decide,h⟩

private theorem permute {A B C D E F G H I J K L M N O P Q : Prop} :
    (A ∨ B ∨ C ∨ D ∨ E ∨ F ∨ G ∨ H ∨ I ∨ J ∨ K ∨ L ∨ M ∨ N ∨ O ∨ P ∨ Q) ↔
    (A ∨ B ∨ C ∨ D ∨ F ∨ H ∨ J ∨ L ∨ N ∨ E ∨ I ∨ M ∨ G ∨ K ∨ O ∨ P ∨ Q) := by
  simp only [or_left_comm]

set_option maxHeartbeats 600000 in
theorem mem_events :
    (j,r) ∈ d.events x t ↔
      (j,r) ∈ History.entryEvents t 0 8 ∨
      (j = 11 ∧ r = ⟨[[.asyncWait .grid]],[]⟩) ∨
      (j,r) ∈ vectorEvents x t ∨
      (∃ m < 16, j = meetAt x t m ∧ r = d.meetRecord (S:=S) t m) ∨
      (t.2.2.val%32 = 0 ∧ ∃ s < 3, j = storeAt x t s ∧ r = stored (S:=S) t (d.subtotal s)) ∨
      (t.2.2.val = 0 ∧ ∃ s < 3, ∃ g < 9, j = readAt x t s g ∧
        r = fetched (S:=S) t g ((d.collect s).read g)) ∨
      (t.2.2.val = 0 ∧ ∃ s < 3, j = outputAt x t s ∧ r = output (S:=S) x t s (d.result s)) ∨
      (j = at290 x t ∧ r = ⟨[[.launchDependents d.trigger]],[]⟩) ∨
        (j = at290 x t + 1 ∧ r = ⟨[[.exit]],[]⟩) := by
  let p := fun m => j = meetAt x t m ∧ r = d.meetRecord (S:=S) t m
  have split_meets : (∃ m < 16, p m) ↔
      (((((j,r) ∈ d.meets x t 0 5 ∨ (j,r) ∈ d.meets x t 5 1) ∨
        (j,r) ∈ d.meets x t 6 6) ∨ (j,r) ∈ d.meets x t 12 1) ∨
        (j,r) ∈ d.meets x t 13 2) ∨ (j,r) ∈ d.meets x t 15 1 := by
    simp only [meet_group]
    have h : (∃ m < 16, p m) ↔ ∃ m, 0 ≤ m ∧ m < 0+(5+1+6+1+2+1) ∧ p m := by
      simp only [Nat.zero_le,true_and]
    rw [h,← group_join,← group_join,← group_join,← group_join,← group_join]
  rw [split_meets,← outputs_group]
  simp only [events,List.mem_append,share_group,read_group,
    List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq,three,and_or_left,or_assoc]
  exact permute

theorem end_bound (x : Batch) (t : S.Thread) : endStep x t ≤ 294 := by
  have h : at43 x t ≤ 45 := by unfold at43; split <;> first | decide | split <;> decide
  have a : leaderCost t.2.2.val ≤ 1 := by unfold leaderCost; split <;> decide
  have b : readerCost t.2.2.val ≤ 40 := by unfold readerCost; split <;> decide
  unfold endStep at290 at274 at231 at222 at179 at150 at107
  split <;> omega

end Lachesis.SpeculativeTree.Chunk.Trace
