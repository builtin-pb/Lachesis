import Kernels.FA4Backward.Main.ComputeValueAcks
import Kernels.FA4Backward.Main.NamedSync
import Kernels.FA4Backward.Main.NamedThreads

/-! # Counting visits to barrier 3 in the compute program

Count the actual barrier actions. In these intervals the tensor
columns are multiples of sixteen, so even their register arguments
cannot be mistaken for the participant group number. -/

namespace Lachesis.Backward.Main.Compute
open Front Setup Script

set_option maxHeartbeats 1250000
set_option maxRecDepth 16384

variable {S : Launches} {D : Setup S} {t : S.Thread}
  {i j m d g pc : Nat} {q : Bool} {f : List Act} {a : Act}

open Classical in
noncomputable def three (t : S.Thread) (a : Act) : Option Unit :=
  if ∃ pc, a = .barrier t pc 3 256 true then some () else none

private theorem tag_selected (t : S.Thread) (pc : Nat) :
    three t (.barrier t pc 3 256 true) = some () := by
  unfold three
  exact if_pos ⟨pc,rfl⟩

private theorem tag_other (ne : ∀ pc, point a ≠ some (.check pc 3)) : three t a = none := by
  unfold three
  apply if_neg
  rintro ⟨pc,rfl⟩
  exact ne pc rfl

theorem three_phase (D : Setup S) (t : S.Thread) (hj : j ≤ (Main.actions D t).length) :
    Named.phase D t 3 j = (((Main.actions D t).take j).filterMap (three t)).length := by
  classical
  induction j with
  | zero => simp [Named.phase]
  | succ i ih =>
    have hi : i < (Main.actions D t).length := hj
    rw [Named.phase,ih hi.le,List.take_succ_eq_append_getElem hi,List.filterMap_append,List.length_append]
    let a := (Main.actions D t)[i]
    have eq : (∃ w, Named.Tag D t 3 i w) ↔ ∃ pc, a = .barrier t pc 3 256 true := by
      constructor
      · rintro ⟨w,h,pc,r⟩
        obtain rfl : w = true := by
          cases w
          · exact False.elim ((by decide : (3 : BarId) ≠ 5) (h rfl))
          rfl
        rw [List.getElem?_eq_getElem hi] at r
        exact ⟨pc,Option.some.inj r⟩
      rintro ⟨pc,e⟩
      exact ⟨true,nofun,pc,by rw [List.getElem?_eq_getElem hi]; exact congrArg some e⟩
    rw [ite_congr (propext eq) (fun _ => rfl) (fun _ => rfl)]
    change _ + _ = _ + ([a].filterMap (three t)).length
    simp only [List.filterMap_cons,List.filterMap_nil,three]
    split <;> rfl

private theorem none_of (h : ∀ a ∈ f, ∀ pc, point a ≠ some (.check pc 3)) :
    f.filterMap (three t) = [] :=
  List.filterMap_eq_nil_iff.mpr fun a ha => tag_other (h a ha)

open private Named.Common Named.program from Kernels.FA4Backward.Main.NamedPending in
theorem pre_tags (D : Setup S) (t : S.Thread) :
    (Load.statBook D t).pre.filterMap (three t) = [] := by
  apply none_of
  intro a ha p
  change a ∈ Load.lead D t ++ before t at ha
  rcases List.mem_append.mp ha with left|right
  · cases Named.program D t a left <;> simp [point,fixed,Main.elect,together,firstAction]
  simp only [before,List.mem_cons,List.not_mem_nil,or_false] at right
  rcases right with rfl|rfl|rfl <;> simp [point,Act.barrier]

private theorem tag_read (t : S.Thread) (pc d g : Nat) :
    three t (.tcLoad t pc (readCol t d g)) = none := by
  apply tag_other
  intro k eq
  have arg : Reduce.address t (readCol t d g) = 3 := (Point.check.inj (Option.some.inj eq)).2
  unfold Reduce.address FA4Causal.Act.tcAdr readCol at arg
  omega

private theorem tag_write (t : S.Thread) (pc d g : Nat) :
    three t (.tcStore t pc (writeCol t d g)) = none := by
  apply tag_other
  intro k eq
  have arg : Reduce.address t (writeCol t d g) = 3 := (Point.check.inj (Option.some.inj eq)).2
  unfold Reduce.address FA4Causal.Act.tcAdr writeCol at arg
  omega

private theorem tag_local {f : Record → Prop} : three t (.localStep f) = none :=
  tag_other fun _ => nofun

private theorem tag_stats :
    (Stats.actions t q g).filterMap (three t) = [] := by
  apply List.filterMap_eq_nil_iff.mpr
  intro a ha
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
  exact tag_local

private theorem tag_writeback :
    (writes t g).filterMap (three t) = [] := by
  apply List.filterMap_eq_nil_iff.mpr
  intro a ha
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
  exact tag_local

private theorem tag_gate {p : Prop} [Decidable p] (h : f.filterMap (three t) = []) :
    (gate p f).filterMap (three t) = [] := by
  unfold gate
  split
  · exact h
  rfl

private theorem tag_zero {f : Nat → Record → Prop} :
    three t (.check pc 0 f) = none := by
  apply tag_other
  intro k e
  exact (by decide : (0 : Nat) ≠ 3) (Point.check.inj (Option.some.inj e)).2

private theorem tag_prior :
    (a1769 D t i).filterMap (three t) = [] := by
  unfold a1769
  apply tag_gate
  unfold prior
  rw [List.filterMap_append]
  have first : (picked D t 1754 [post96 t]).filterMap (three t) = [] := by
    unfold picked
    rw [List.filterMap_cons,show three t (Main.elect t 1754) = none from tag_zero]
    exact tag_gate (by rw [List.filterMap_cons,show three t (post96 t) = none from tag_local]; rfl)
  rw [first]
  simp only [List.filterMap_cons,List.filterMap_nil,Act.tcWait,Act.warpBarrier,
    together,fixed,tag_zero,tag_local,List.append_nil] <;> rfl

theorem tagged_scores (D : Setup S) (t : S.Thread) (i : Nat) :
    (a1723 t i ++ a1735 t ++ a1769 D t i ++ probActs t).filterMap (three t) = [()] := by
  have first : (a1723 t i).filterMap (three t) = [] := by
    apply none_of
    intro a ha
    simp only [a1723,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl <;> exact fun _ => nofun
  simp only [List.filterMap_append,first,tag_prior,a1735,probActs,
    List.filterMap_cons,List.filterMap_nil,tag_read,tag_stats,tag_write,
    Act.tcWait,together,fixed,tag_zero,tag_local,tag_selected] <;> rfl

private theorem tag_pair :
    (signalPair D t pc g).filterMap (three t) = [] := by
  unfold signalPair picked
  rw [List.filterMap_cons,show three t (Main.elect t pc) = none from tag_zero]
  apply tag_gate
  simp only [List.filterMap_cons,List.filterMap_nil,Act.signal,fixed,tag_local] <;> rfl

private theorem tag_release :
    (releaseRow t g).filterMap (three t) = [] := by
  unfold releaseRow
  apply tag_gate
  simp only [List.filterMap_cons,List.filterMap_nil,Act.signal,tag_local] <;> rfl

theorem tagged_probs (D : Setup S) (t : S.Thread) (i : Nat) :
    (probabilities D t i).filterMap (three t) = [(),()] := by
  rw [probabilities,List.filterMap_append,tagged_scores]
  simp only [notify,List.filterMap_append,a2358,List.filterMap_cons,List.filterMap_nil,
    Act.tcWait,together,fixed,tag_zero,tag_local,tag_selected,tag_pair,tag_release] <;> rfl

theorem tagged_lo (t : S.Thread) (i : Nat) :
    (lowActs t i).filterMap (three t) = [()] := by
  have first : (a2375 t i).filterMap (three t) = [] := by
    apply none_of
    intro a ha
    simp only [a2375,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl <;> exact fun _ => nofun
  simp only [lowActs,List.filterMap_append,first,a2392,a2500,List.filterMap_cons,
    List.filterMap_nil,tag_read,tag_stats,tag_write,Act.tcWait,together,fixed,tag_zero,
    tag_local,tag_selected,Issuer.after,Issuer.waitAt,Act.poll] <;> rfl

theorem tagged_hi (t : S.Thread) (i : Nat) :
    (highActs t i).filterMap (three t) = [()] := by
  have fifth : (a2505 t).filterMap (three t) = [] := tag_gate tag_writeback
  have last : (a2654 t).filterMap (three t) = [] := tag_gate tag_writeback
  simp only [highActs,List.filterMap_append,a2544,a2652,reuse,fifth,last,List.filterMap_cons,
    List.filterMap_nil,tag_read,tag_stats,tag_write,Act.tcWait,together,fixed,tag_zero,
    tag_local,tag_selected,Issuer.after,Issuer.waitAt,Act.poll] <;> rfl

theorem tagged_turn (D : Setup S) (t : S.Thread) (i : Nat) :
    (iteration D t i).filterMap (three t) = [(),(),(),(),()] := by
  have endGate : (a2740 t).filterMap (three t) = [] := by
    unfold a2740
    apply tag_gate
    simp only [a2743,List.filterMap_cons,List.filterMap_nil,Act.signal,fixed,copy,tag_local] <;> rfl
  simp only [iteration,List.filterMap_append,tagged_probs,tagged_lo,tagged_hi,returned,
    a2697,tag_pair,tag_writeback,send,a2735,endGate,tag_release,
    List.filterMap_cons,List.filterMap_nil,Act.tcWait,Act.warpBarrier,together,fixed,
    tag_zero,tag_local,tag_selected] <;> rfl

theorem page_tags (D : Setup S) (t : S.Thread) (i : Nat) :
    (((Load.statBook D t).page i).filterMap (three t)).length = 5*i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have eq : (Load.statBook D t).page (i+1) =
        (Load.statBook D t).page i ++ iteration D t i := by
      unfold Load.Book.page
      rw [← List.range'_append_1,Nat.zero_add,List.flatMap_append]
      simp [Load.statBook]
    rw [eq,List.filterMap_append,tagged_turn,List.length_append,ih]
    simp [Nat.mul_succ]

end Lachesis.Backward.Main.Compute
#print axioms Lachesis.Backward.Main.Compute.page_tags
