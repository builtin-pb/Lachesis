import Kernels.MoeDispatch.Launch.Exit
import Kernels.MoeDispatch.Prepare.Plan
import Kernels.MoeDispatch.Sanitize.Plan
import Kernels.MoeDispatch.Expert.Plan
import Kernels.MoeDispatch.Stage.Plan

/-! # Blocking records on local paths

Prepare and staged returns each have a single meeting.
Start and grid waits are handled by the launch rules.
-/

namespace Lachesis.Dispatch
open Front Exec
variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {P : H.Prefix t (fun _ => True)} {r x u m i v : Nat} {d : Bool}

def interrupts (r : Record) : Bool :=
  r.fails || r.own.flatten.any fun x => match x with
    | .acc a => a.op.blocks
    | _ => false

private theorem quiet {rs : Actions} {a : Record}
    (mem : (i,a) ∈ rs) (all : rs.all (fun p => !interrupts p.2)) :
    interrupts a = false := by simpa using List.all_eq_true.mp all _ mem

private theorem clean {a : Record} (h : interrupts a = false) : a.fails = false :=
  (Bool.or_eq_false_iff.mp h).1

private theorem admission_ok (k : Nat) :
    (admission k).all (fun p => !interrupts p.2) = true := by unfold admission; split <;> rfl

namespace Prepare.Plan
variable (p : Plan P r u)

theorem only {a : Record}
    (mem : (i,a) ∈ actions (S := S) t r u p.first p.prev p.phase p.meeting)
    (bad : interrupts a = true) :
    i = joinAt (entry t.1.val) u ∧ a = barrier (S := S) t 0 Site.prepareBarrier p.meeting := by
  simp only [actions,List.mem_append] at mem
  rcases mem with ((((m|m)|m)|m)|m)|m
  · exact False.elim (Bool.false_ne_true ((quiet m (admission_ok _)).symm.trans bad))
  · exact False.elim (Bool.false_ne_true ((quiet m rfl).symm.trans bad))
  · have h : (update t.1.val r (entry t.1.val) u p.prev).all (fun p => !interrupts p.2) = true := by
      unfold update; split <;> rfl
    exact False.elim (Bool.false_ne_true ((quiet m h).symm.trans bad))
  · exact Prod.mk.inj (List.mem_singleton.mp m)
  · exact False.elim (Bool.false_ne_true ((quiet m rfl).symm.trans bad))
  · exact False.elim (Bool.false_ne_true ((quiet m rfl).symm.trans bad))

include p in
theorem finishes : P.Finishes := by
  apply P.finishes p.walk ⟨_,List.mem_append_right _ (List.mem_singleton_self _)⟩
  intro a mem
  cases h : interrupts a with
  | false => exact clean h
  | true =>
    rw [(p.only mem h).2]
    rfl

end Prepare.Plan

namespace Sanitize.Plan
variable (p : Plan P r m x)

theorem quiet_at {a : Record}
    (mem : (i,a) ∈ actions (S := S) t.1 r C.capacity m x p.first p.phase p.count) :
    interrupts a = false := by
  refine quiet mem ?_
  unfold actions
  simp only [List.all_append,admission_ok,Bool.true_and]
  split_ifs <;> rfl

include p in
theorem finishes : P.Finishes :=
  P.finishes p.walk ⟨_,List.mem_append_right _ (List.mem_singleton_self _)⟩
    (fun _ mem => clean (p.quiet_at mem))

end Sanitize.Plan

namespace Expert.Plan
variable (p : Plan P r m v d)

theorem quiet_at {a : Record}
    (mem : (i,a) ∈ actions (S := S) t.1 r C.capacity m v d p.first p.received p.y) :
    interrupts a = false := by
  refine quiet mem ?_
  unfold actions receive
  simp only [List.all_append,admission_ok,Bool.true_and]
  split <;> rfl

include p in
theorem finishes : P.Finishes :=
  P.finishes p.walk ⟨_,List.mem_append_right _ (List.mem_singleton_self _)⟩
    (fun _ mem => clean (p.quiet_at mem))

end Expert.Plan

namespace Stage.Plan
variable (p : Plan P r m x u d)

set_option maxRecDepth 5000 in
theorem only {a : Record}
    (mem : (i,a) ∈ actions (S := S) t r C.capacity m x u d p.first p.phase p.count p.vs p.meeting)
    (bad : interrupts a = true) :
    d = false ∧ i = joinAt (entry t.1.val) x u m p.count ∧
      a = barrier (S := S) t 0 Site.stageBarrier p.meeting := by
  simp only [actions,List.mem_append] at mem
  rcases mem with (((q|q)|q)|q)|q
  · exact False.elim (Bool.false_ne_true ((quiet q (admission_ok _)).symm.trans bad))
  · exact False.elim (Bool.false_ne_true ((quiet q rfl).symm.trans bad))
  · split at q
    · contradiction
    next nd =>
      rcases List.mem_append.mp q with tests|hit
      · have idle := quiet tests (by rw [List.all_append]; split <;> rfl)
        exact False.elim (Bool.false_ne_true (idle.symm.trans bad))
      exact ⟨Bool.eq_false_iff.mpr nd,Prod.mk.inj (List.mem_singleton.mp hit)⟩
  · have idle := quiet q (by unfold signal; split <;> rfl)
    exact False.elim (Bool.false_ne_true (idle.symm.trans bad))
  · exact False.elim (Bool.false_ne_true ((quiet q rfl).symm.trans bad))

include p in
theorem finishes : P.Finishes := by
  apply P.finishes p.walk ⟨_,List.mem_append_right _ (List.mem_singleton_self _)⟩
  intro a mem
  cases h : interrupts a with
  | false => exact clean h
  | true =>
    rw [(p.only mem h).2.2]
    rfl

end Stage.Plan

end Lachesis.Dispatch
