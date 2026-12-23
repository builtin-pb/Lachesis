import Proofs.Kit.Matrix.Grant
import Proofs.Kit.Barriers.Handles.History
import Proofs.Kit.Barriers.Continue.Basic
import Proofs.Kit.Barriers.Continue.Range

/-!
# Progress for the two size-dependent allocation instructions

The grant can start at column zero. A deallocation must use the
address actually returned. Even at the end of a partial run, the
slot proof gives a preceding grant and its physical bounds.
-/

namespace Lachesis.Flow.Barriers.GrantSlot
open Front Prog Warp Exec.Protocol

def operation (z : Instr Nat) := z matches .alloc .. | .dealloc ..

variable {ℓ : KLaunch} {d : KDecoded} {a : GrantSlot} {v : String} {b : Nat}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {t : Fin ℓ.nctas × Fin ℓ.nthreads} {x n : Src Nat} {width o k : Nat} {s : State}
  {E : Type} {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  {q : BarId} {Q : Type} [DecidableEq Q] {desc : Description Q}
  {g : Schedule Q LocalWord Nat} {finish : Q}

/-- An allocation can choose column zero on the strength of the local
operand checks alone. Only deallocation needs the published handle. -/
theorem progress_of_free {remaining : Instr Nat → Bool} {fuel levels}
    (ready : desc.Evidence d g) (block : Blocks desc d ℓ v finish)
    (good : a.check desc d.body fuel levels)
    (size : (nUnits a.columns).isSome)
    (space : (((ℓ.prog d).env t).bytes (.sp .shared) 4 4 a.address).isSome)
    (hr : (ℓ.prog d).Runs runs)
    (run : Run ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t) s)
    (live : s.fault = false)
    (free : ∀ {guard x n}, d.body[s.pc]? = some (guard,.dealloc x n) →
      guard.eval ((ℓ.prog d).env t) s = some true → Can ((ℓ.prog d).env t) s (.dealloc x n))
    (other : Operands.Needed (fun i => remaining i && !operation i) d ℓ t s) :
    Operands.Needed remaining d ℓ t s := by
  have watch := Watch.certified (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp good).1).2
  intro guard z here on need ns read
  by_cases op : operation z
  · cases z <;> try contradiction
    case alloc =>
      obtain ⟨_,values,pass⟩ := watch.atEnd block ready hr run live here on rfl
      obtain ⟨addr,m,hx,hn,rfl⟩ := mapM_two values
      have args : addr = a.address ∧ m = a.columns := by
        simpa [parameters] using (beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp pass).1).2)
      obtain ⟨rfl,rfl⟩ := args
      obtain ⟨_,legal⟩ := Option.isSome_iff_exists.mp size
      have sides : ((ℓ.prog d).env t).sides = some [.own] := by
        simp [Env.sides,env_pair block.unpaired t]
      refine Can.allocate sides ?_ hx hn legal space
      intro b hb
      obtain rfl := List.mem_singleton.mp hb
      exact ⟨rfl,fun _ _ => rfl⟩
    case dealloc => exact free here on
  exact other here on (by simp [op,need]) ns read

theorem progress {remaining : Instr Nat → Bool} {fuel levels}
    (ready : desc.Evidence d g) (block : Blocks desc d ℓ v finish)
    (good : a.check desc d.body fuel levels)
    (addr : ∀ t, a.address = (desc.crew.memberAt (ℓ := ℓ) (fun _ _ => 0) t).inp.base+b)
    (size : (nUnits a.columns).isSome)
    (space : (((ℓ.prog d).env t).bytes (.sp .shared) 4 4 a.address).isSome)
    (fresh : FreshBarrier d.body a.barrier a.grant q) (delivery : Delivers ℓ G)
    (hr : (ℓ.prog d).Runs runs) (he : (ℓ.prog d).Executes runs G) (adm : G.Admitted)
    (run : Run ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t) s)
    (live : s.fault = false)
    (other : Operands.Needed (fun i => remaining i && !operation i) d ℓ t s) :
    Operands.Needed remaining d ℓ t s := by
  classical
  refine progress_of_free ready block good size space hr run live ?_ other
  intro guard x n here on
  have watch := Watch.certified (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp good).1).2
  obtain ⟨_,values,pass⟩ := watch.atEnd block ready hr run live here on rfl
  obtain ⟨m,hn,rfl⟩ := mapM_one values
  have args : (t.2.val/32 = a.issuer ∧ s.pc = a.free) ∧ m = a.columns := by
    simpa [parameters,Bool.and_eq_true] using (Bool.and_eq_true_iff.mp pass).1
  obtain ⟨⟨role,pc⟩,rfl⟩ := args
  choose traces _ using fun u => of_run (hr.1 u).choose_spec
  obtain ⟨trace,rfl⟩ := of_run run
  let T := Function.update traces t trace
  have eq : T t = trace := Function.update_self ..
  have A := verified (tape := T) good block ready hr addr
  obtain ⟨_,line⟩ := A.lines.release
  rw [←pc,here] at line
  cases line
  have reg := A.register he adm fresh delivery (t := t) (i := (runs t).length) role le_rfl
  rw [eq] at reg
  obtain ⟨_,_,store,ret⟩ := reg live pc
  obtain ⟨o,k,h,rfl⟩ := A.stored he adm store
  have len := h.limit
  rw [Nat.mod_eq_of_lt (by omega)] at ret
  exact Can.free (x := .reg a.dst) ret hn h.size len

end Lachesis.Flow.Barriers.GrantSlot
