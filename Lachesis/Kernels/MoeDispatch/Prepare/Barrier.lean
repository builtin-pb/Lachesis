import Kernels.MoeDispatch.Prepare.Plan
import Kernels.MoeDispatch.Bar.Path

/-! # The first warp's phase hand-off

There is one barrier. The records before it have at most one event stage,
so every lane sees ordinal zero there.
-/

namespace Lachesis.Dispatch.Prepare
open Front Exec
variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {P : H.Prefix t (fun _ => True)}
    {r v i : Nat}

private theorem one_stage {first prev phase meet} {z : Record}
    (mem : (i,z) ∈ actions (S := S) t r v first prev phase meet)
    (hi : i < joinAt (entry t.1.val) v) : z.own[1]? = none := by
  simp only [actions, List.mem_append] at mem
  rcases mem with ((((m|m)|m)|m)|m)|m
  · unfold admission at m
    split at m <;> simp only [List.mem_singleton,Prod.mk.injEq,List.not_mem_nil] at m
    rw [m.2]; rfl
  · simp only [beginGrid,trigger,List.mem_append,List.mem_cons,List.not_mem_nil,
      or_false,Prod.mk.injEq] at m
    rcases m with (⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩)|⟨_,rfl⟩ <;> rfl
  · unfold update at m
    split at m
    · simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at m
      rcases m with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩ <;> rfl
    contradiction
  · exact (hi.ne (Prod.mk.inj (List.mem_singleton.mp m)).1).elim
  · simp only [clear,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at m
    rcases m with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩ <;> rfl
  · rw [((Prod.mk.inj (List.mem_singleton.mp m)).2)]
    rfl

theorem before (p : Plan P r v) (cut : i < P.cut) (hi : i < joinAt (entry t.1.val) v) :
    ¬ H.barAt t i := by
  rintro ⟨pc,m,z,hz⟩
  have eq : P.recd i = Bar.arrival (S.prog.env t) pc m z := Option.some.inj ((P.agree _ cut).symm.trans hz)
  have short : (P.recd i).own[1]? = none := by
    rcases (p.walk.path.at_step (Nat.zero_le i) (by omega)).2 with silent|act
    · rw [silent]; rfl
    · exact one_stage act hi
  rw [eq] at short
  have step : ((Bar.arrival (S.prog.env t) pc m z).own[1]?).isSome = true := rfl
  rw [short] at step
  cases step

theorem meeting_at (p : Plan P r v) (cut : joinAt (entry t.1.val) v < P.cut) :
    H.barAt t (joinAt (entry t.1.val) v) := by
  have name := (p.walk.path.record
    (k := joinAt (entry t.1.val) v) (r := barrier (S := S) t 0 Site.prepareBarrier p.meeting)
    (by simp [actions])).2.2
  refine ⟨Site.prepareBarrier,0,p.meeting,?_⟩
  rw [P.agree _ cut,name]
  rfl

end Lachesis.Dispatch.Prepare
#print axioms Lachesis.Dispatch.Prepare.meeting_at
