import Kernels.GemmFp4.LedgerCalls

/-! # Arrival and signal events in the implementing records -/
namespace Lachesis.GemmFp4
open Front Static Warp
open Flow (State Took)
set_option maxRecDepth 30000
set_option maxHeartbeats 2800000

variable {ℓ : KLaunch} {t : Thread ℓ} {s z : State} {r : StepOut Loc}
local notation "Eₜ" => Prog.env (ℓ.prog text.program) t

theorem arrival_record {env : Env Reg Loc} {a d x : Nat} {fp : List Loc} {sp : Win} {o : Strength (Rd × Wr)}
    (mb : env.mbar sp a = some fp) (lt : x < 2^32)
    (run : Took env s (.arrive o sp d (.imm a) (.imm 1) (.imm x)) r z) :
    ∃ v, r = ⟨[[.acc ⟨fp,.rmw o (.mb 1 x) (some .ret) v⟩]],[]⟩ := by
  obtain ⟨told,pick,step⟩ := run
  simp only [Instr.step,TState.val,mb,Option.bind_eq_bind,Option.bind_some,Nat.mod_eq_of_lt lt,
    show mbCount (1 % 2^32) = some ⟨1,by decide⟩ by rfl,Option.pure_def] at step
  cases step
  exact ⟨_,rfl⟩

theorem commit_both {env : Env Reg Loc} {a b d : Nat} {l l' : List Loc}
    (both : (env.dests .cluster (some 3)).map (fun p => (p.1,p.2 a)) = [(.cluster,some b),(.cluster,some d)])
    (first : env.mbar .cluster b = some l) (second : env.mbar .cluster d = some l')
    (run : Took env s (.commit (.imm a) (some (.imm 3))) r z) :
    ∃ x y, r = ⟨[[.issue .commit,.issue .commit]],
      [[.signal l (.mb 1 0) x],[.signal l' (.mb 1 0) y]]⟩ := by
  obtain ⟨told,pick,step⟩ := run
  have mask : (some (Src.imm 3)).mapM (s.val env) = some (some 3) := rfl
  simp only [Instr.step,TState.val,mask,Option.bind_eq_bind,Option.bind_some] at step
  generalize env.dests .cluster (some 3) = ds at both step
  obtain ⟨⟨sp,u⟩,⟨sp',v⟩,rfl⟩ := List.length_eq_two.mp (by simpa using congrArg List.length both : ds.length = 2)
  simp only [List.map_cons,List.map_nil,List.cons.injEq,Prod.mk.injEq] at both
  obtain ⟨⟨rfl,one⟩,⟨rfl,two⟩,_⟩ := both
  simp [List.zipIdx,List.mapM_cons,one,two,first,second] at step
  exact ⟨_,_,step.1.symm⟩

theorem Contract.commit_record (h : Contract ℓ text.program) {o : Nat} (hi : o + 8 ≤ 228352) (al : o % 8 = 0)
    (run : Took Eₜ s (.commit (.imm (place (rank t) o)) (some (.imm 3))) r z) :
    ∃ x y, r = ⟨[[.issue .commit,.issue .commit]],
      [[.signal (bytes (2 * pair t) o 8) (.mb 1 0) x],[.signal (bytes (2 * pair t + 1) o 8) (.mb 1 0) y]]⟩ := by
  exact commit_both (h.both (rank_lt t) (by omega)) (h.mbar (.pair 0 (by decide)) hi al)
    (h.mbar (.pair 1 (by decide)) hi al) run

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.Contract.commit_record
