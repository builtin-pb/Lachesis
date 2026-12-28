import Kernels.FA4SplitContext.CScanLaunch
import Kernels.FA4SplitContext.CombineTransfers

/-! # No asynchronous unit reads any byte during request selection -/

namespace Lachesis.FA4SplitContext.CScan
open Front Lachesis.Flow Prepare

variable {c : FA4SplitContext.Call} {S : Launches} {p a : Launched} {t : S.Thread} {b : Nat}
  {P : List (Option Nat × Loc) → List (Option Nat × Loc) → Prop}

private theorem start_perm : Combine.Permitted P start := by
  rintro _ _ rfl h
  exact (h rfl).elim

private theorem grid_perm : Combine.Permitted P grid := by
  rintro _ _ rfl h
  exact (h rfl).elim

private theorem exit_perm : Combine.Permitted P Combine.exitEvent := by
  rintro _ _ rfl h
  exact (h rfl).elim

private theorem common_perm : ∀ x ∈ prefixScan t c p a, Combine.Permitted P x := by
  have fetch_perm : ∀ x ∈ fetch c (S.prog.env t).lane 29 (word c p.ℓ (S.prog.env t).lane) c.q,
      Combine.Permitted P x := by
    unfold fetch
    split <;> simp [Combine.perm_read]
  simp only [prefixScan,args,param,pair,first,readQ,Tile.rounds,List.forall_mem_cons,
    List.forall_mem_append,start_perm,Combine.perm_read,Combine.perm_twins,
    Combine.perm_exchange,fetch_perm,List.not_mem_nil,false_implies,implies_true,true_and,and_true]
  exact fetch_perm

theorem front_perm : ∀ x ∈ front t c p a b, Combine.Permitted P x := by
  have prior_perm : ∀ x ∈ prior (S.prog.env t) c b, Combine.Permitted P x := by
    unfold prior
    split <;> simp [Combine.perm_exchange]
  simp only [front,choices,reads,List.forall_mem_cons,List.forall_mem_append,common_perm,
    prior_perm,Combine.perm_exchange,Combine.perm_read,grid_perm,List.not_mem_nil,
    false_implies,implies_true,true_and,and_true]
  exact ⟨common_perm,prior_perm⟩

theorem back_perm : ∀ x ∈ back t c p a, Combine.Permitted P x := by
  simp only [back,List.forall_mem_cons,List.forall_mem_append,common_perm,
    exit_perm,List.not_mem_nil,false_implies,implies_true,true_and,and_true]
  exact common_perm

end Lachesis.FA4SplitContext.CScan

#print axioms Lachesis.FA4SplitContext.CScan.front_perm
#print axioms Lachesis.FA4SplitContext.CScan.back_perm
