import Proofs.FA4Clc.Steer.Ready
import Proofs.FA4Clc.Steer.Values

/-! # The two sources of initial values for the symbolic controller -/

namespace Lachesis.FA4Clc.Proof

open Exec.Protocol Flow Flow.Barriers Flow.Barriers.Walk Front

variable {d : KDecoded} {ℓ : KLaunch} {g : Schedule Cut LocalWord Nat}

structure Prepared (d : KDecoded) (g : Schedule Cut LocalWord Nat) (p : Program) : Prop where
  sregs : d.sregs = [.tid .x,.ctaid .x,.ctaid .y,.ctaid .z]
  slots : Warp.slots 262144 d
  names : (d.V.vars.map (·.name)).Nodup
  clean : d.body.all (fun gi => !Warp.writesParam gi.2)
  pairs : ∀ {pc : Nat} {g : Guard Nat} {l h : Nat} {src}, d.body[pc]? = some (g,Instr.ld .weak (.sp .shared) 8 [l,h] src) → g = none
  code : p.code = d.body.toArray
  ok : p.checked
  sync : broadcasts d p
  check : ∀ l ∈ description.crew.lanes,
    refinement.check (refinement.go p g l) 1024 root (entry ((l.start.constants.lookup 0).getD 0))

theorem prepared (h : steering d g) : ∃ p, Prepared d g p := by
  simp only [steering,arguments,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,
    List.all_eq_true,Option.any_eq_true] at h
  obtain ⟨⟨⟨⟨⟨start,slot⟩,names⟩,clean⟩,pairs⟩,p,found,sync,check⟩ := h
  simp only [prepare,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at found
  obtain ⟨_,_,_,_,⟨⟩,ok,rfl⟩ := found
  refine ⟨_,start,slot,names,List.all_eq_true.mpr clean,?_,rfl,(Option.guard_eq_some' _).mp ok,sync,check⟩
  intro pc g l h src site
  exact Option.isNone_iff_eq_none.mp (pairs _ (List.mem_of_getElem? site))

theorem Prepared.start {p : Program} (ok : Prepared d g p) (one : ℓ.block = (512,1,1))
    (t : Fin ℓ.nctas × Fin ℓ.nthreads) (σ : Valuation)
    (xyz : (σ 1,σ 2,σ 3) = pos ℓ.grid t.1.val) :
    (entry t.2.val).HoldsAt σ ((ℓ.prog d).env t).start := by
  have x := congrArg Prod.fst xyz
  have y := congrArg (fun a => a.2.1) xyz
  have z := congrArg (fun a => a.2.2) xyz
  refine ⟨rfl,holds_bank ?_⟩
  intro z mem
  simp only [entry,List.mem_cons,List.not_mem_nil,or_false] at mem
  change ∃ n, d.sregs[z.1]?.map (sregOf (ℓ.clusters) ℓ.block ℓ.gridid t.1 ((ℓ.prog d).env t)) = some n ∧ _
  rw [ok.sregs]
  rcases mem with rfl|rfl|rfl|rfl
  · refine ⟨t.2.val,?_,fits_term .. |>.mpr rfl⟩
    change some (t.2.val % ℓ.block.1) = _
    have size : ℓ.nthreads = ℓ.block.1 := by simp [KLaunch.nthreads,one]
    rw [Nat.mod_eq_of_lt (t.2.isLt.trans_eq size)]
  all_goals refine ⟨_,rfl,(fits_term ..).mpr ?_⟩
  · exact x
  · exact y
  · exact z

#print axioms prepared
#print axioms Prepared.start
end Lachesis.FA4Clc.Proof
