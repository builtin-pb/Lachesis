import Kernels.MoeDispatch.Combine.Replay
import Kernels.MoeDispatch.Launch.Local

/-! # Instructions that can block in combine

Only the exchange poll, two CTA barriers and the intervening ballot
have a blocking access. The startup and grid waits have their own rules. -/

namespace Lachesis.Dispatch.Combine
open Front Lachesis.Flow

variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {ok : Record → Prop} {P : H.Prefix t ok} {a : Routes} {r : Record} {i : Nat}

inductive Pause (p : Plan P a) : Nat → Record → Prop where
  | spin (lane : t.2.2.val < 8) :
      Pause p (pollStart t.2.1.val t.2.2.val (entry t.1.val+14)+8)
        (Dispatch.spin (heapBytes t.1.val (t.1.val%8) (At.combine C.capacity t.2.2.val) 4)
          (reply p.f p.c 0) p.s)
  | initial : Pause p (barStep (S:=S) t) (barrier (S:=S) t 0 Site.combineBar p.data.initial)
  | voted (hn : active (S:=S) t C) (hw : t.2.2.val < 32) :
      Pause p (voteStep (S:=S) t)
        (ballot (S:=S) t 1 Site.combineVote (ind (a.active t.2.2.val)) p.data.vote)
  | rows (hn : active (S:=S) t C) :
      Pause p (rowsStep (S:=S) t a) (barrier (S:=S) t (rowMeet t.2.2.val) Site.combineRows p.data.rows)

private theorem quiet {rs : Actions} (mem : (i,r) ∈ rs) (bad : interrupts r)
    (all : rs.all (fun p => !interrupts p.2)) : False := by
  have h := List.all_eq_true.mp all _ mem
  simp [bad] at h

set_option maxRecDepth 7000 in
private theorem loop_quiet {κ x j s u st : Nat} {d : Rows} {v : Nat → Vector} {f : Bool}
    (mem : (i,r) ∈ activity κ x C j s d u st v f) (bad : interrupts r) : False := by
  simp only [activity,List.mem_append] at mem
  rcases mem with ((count|vectors')|trig)|out
  · exact quiet count bad rfl
  · obtain ⟨_,_,m⟩ := List.mem_flatMap.mp vectors'
    rcases List.mem_append.mp m with pulls'|store'
    · obtain ⟨_,_,m⟩ := List.mem_flatMap.mp pulls'
      exact quiet m bad rfl
    exact quiet store' bad rfl
  · exact quiet trig bad rfl
  exact quiet out bad rfl

namespace Plan
variable (p : Plan P a)

set_option maxRecDepth 7000 in
theorem only (mem : (i,r) ∈
    (admission t.1.val ++ grid (S:=S) t.1 (entry t.1.val) ++
      announce (S:=S) t.1 C (t.1.val%8) t.2.1.val t.2.2.val (entry t.1.val+14) p.f p.c p.s) ++
    records (S:=S) t C a p.data) (bad : interrupts r) : Pause p i r := by
  rcases List.mem_append.mp mem with front'|back'
  · rcases List.mem_append.mp front' with init|send
    · rcases List.mem_append.mp init with adm|grid'
      · exact (quiet adm bad (by unfold admission; split <;> rfl)).elim
      exact (quiet grid' bad rfl).elim
    unfold announce at send
    split at send
    case isFalse => contradiction
    simp only [List.mem_append] at send
    rcases send with ((phase|signal')|spin')|acquire
    · exact (quiet phase bad rfl).elim
    · exact (quiet signal' bad (by split <;> rfl)).elim
    · split at spin'
      case isFalse => contradiction
      rcases List.mem_cons.mp spin' with arg|poll
      · rw [(Prod.mk.inj arg).2] at bad; contradiction
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp poll)
      exact .spin (by assumption)
    exact (quiet acquire bad rfl).elim
  unfold records at back'
  split at back'
  case isFalse =>
    rcases List.mem_cons.mp back' with first|ex
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj first
      exact .initial
    exact (quiet ex bad rfl).elim
  rename_i hn
  rcases List.mem_append.mp back' with pre|loop'
  case inr => exact (loop_quiet loop' bad).elim
  rcases List.mem_append.mp pre with first|middle'
  · rcases List.mem_cons.mp first with bar|arg
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj bar
      exact .initial
    exact (quiet arg bad rfl).elim
  rcases List.mem_append.mp middle' with warp|bar
  case inr =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp bar)
    exact .rows hn
  split at warp
  case isFalse => contradiction
  simp only [firstWarp,List.mem_append] at warp
  rcases warp with ((idx|vote')|count)|rank'
  · exact (quiet idx bad (by unfold fetchIndex; split <;> rfl)).elim
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp vote')
    exact .voted hn (by assumption)
  · exact (quiet count bad (by unfold publishCount; split <;> rfl)).elim
  exact (quiet rank' bad (by split <;> rfl)).elim

theorem clean (p : Plan P a) {i r}
    (mem : (i,r) ∈
    (admission t.1.val ++ grid (S:=S) t.1 (entry t.1.val) ++
      announce (S:=S) t.1 C (t.1.val%8) t.2.1.val t.2.2.val (entry t.1.val+14) p.f p.c p.s) ++
    records (S:=S) t C a p.data) : r.fails = false := by
  cases h : interrupts r with
  | false => exact (Bool.or_eq_false_iff.mp h).1
  | true => cases p.only mem h <;> rfl

include p in
theorem finishes : P.Finishes := by
  apply P.finishes (p.front.join p.back) _ (fun _ mem => p.clean mem)
  unfold records
  split
  · exact ⟨_,List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton_self _)))⟩
  · exact ⟨_,List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))⟩

end Plan
end Lachesis.Dispatch.Combine
#print axioms Lachesis.Dispatch.Combine.Plan.finishes
