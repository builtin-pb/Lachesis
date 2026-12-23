import Proofs.Snapshot.Fp8Gemm.Defined.Constants
import Proofs.Snapshot.Fp8Gemm.Defined.Commits
import Proofs.Snapshot.Fp8Gemm.Defined.Reached
import Proofs.Snapshot.Fp8Gemm.Iterations.MmaMask

/-! # The fields of a cancellation answer, and the commits' masks

A field of an answer is read only under the predicate that the answer names a cluster. A commit's mask names CTAs of
the cluster. -/
namespace Lachesis.Gemm.Defined
open Front Project Project.Defined Flow
open Lachesis.Flow (Term)

/-- The query that set the predicate `f`, on the same answer, `n` lines before. -/
noncomputable def asked (l : Flow.Line) (p : Nat) : Bool := match l with
  | (some (f,true),.clcQuery _ (.reg r) 64 (some _)) => f != r && (List.range 10).any fun n => decide (n < p) &&
      program.body[p-n-1]? == some (none,.clcQuery f (.reg r) 64 none) && Interval.check ⟨p-n-1+1,p,[f,r]⟩ program.body
  | (_,.clcQuery _ _ _ (some _)) => false
  | _ => true

def group : Term := .unary (.cvt 16 32 false) (.binary (.shl 32) (.lit 3) (.binary (.add 32)
  (.binary (.shl 32) (.var 213) (.lit 1)) (.binary (.and 32) (.var 212) (.lit 4294967294))))
def mask : Term := .ternary .selp group (.lit 0) (.binary (.setp .eq 32 false) (.var 16) (.lit 0))

set_option maxRecDepth 64000
section
set_option maxHeartbeats 20000000

theorem asks : program.body.zipIdx.all (fun (l,p) => asked l p) = true := by by_reduction

theorem codes : program.body.zipIdx.all (fun (l,p) => match l.2 with
    | .commit _ (some (.reg d)) => p == 997 && d == 215 || p == 1013 && d == 712
    | .commit .. => false
    | _ => true) = true ∧ resolve program.body [1002,1024] 1013 [212,213,16] 20 712 = some mask ∧
    (table[1013]?).any (fun a => a.sure.testBit 16) = true := by
  exact ⟨by by_reduction,by by_reduction,by by_reduction⟩

theorem masks : ∀ x < 2, ∀ y < 2, ∀ z, ∀ ρ : Valuation, ρ 212 = x → ρ 213 = y → ρ 16 = z → mask.eval ρ < 16 := by
  intro x hx y hy z ρ e e' e''
  have small : group.eval ρ < 16 := by
    simp only [group,Term.eval,e,e']
    interval_cases x <;> interval_cases y <;> decide
  simp only [mask,Term.eval]
  change (if _ = 0 then 0 else group.eval ρ) < 16
  split <;> omega
end

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {h : Host ℓ program a b c} (v : View h runs G) {t : Thread ℓ} {k : Nat} {g : Guard Nat}
local notation "S" => Trace.st (v.run t) k
local notation "Eₜ" => Prog.env (ℓ.prog program) t

variable (live : k ≤ (runs t).length) (good : ∀ j < k, Ready ((ℓ.prog program).env t) ((v.run t).st j))
include live good

theorem answered {d : Nat} {x : Src Nat} {o : Nat} {fld : Nat × Nat} (clean : ∀ j ≤ k, ((v.run t).st j).fault = false)
    (on : g.eval Eₜ (S) = some true)
    (site : program.body[(S).pc]? = some (g,.clcQuery d x o (some fld))) : Can Eₜ (S) (.clcQuery d x o (some fld)) := by
  have line := List.all_eq_true.mp asks _ (List.mk_mem_zipIdx_iff_getElem?.2 site)
  unfold asked at line
  dsimp only at line
  split at line <;> rename_i eq
  rotate_left
  · cases line
  · exact (eq _ _ _ _ _ rfl).elim
  cases eq
  rename_i f r
  simp only [Bool.and_eq_true,bne_iff_ne,List.any_eq_true,decide_eq_true_eq,beq_iff_eq] at line
  obtain ⟨ne,n,-,⟨pos,here⟩,cert⟩ := line
  obtain ⟨j,lt,pc,_,keep⟩ := Interval.source (v.run t) cert (by rw [v.start]; rfl) live (by omega) le_rfl
  have valid := (good j lt).valid ((v.run t).step (List.getElem?_eq_getElem (by omega : j < (runs t).length)))
  have code : (Eₜ).code[((v.run t).st j).pc]? = some (none,.clcQuery f (.reg r) 64 none) := by rw [pc]; exact here
  obtain ⟨frame,-,active⟩ := effect valid (clean _ (by omega)) code
  obtain ⟨_,run⟩ := active rfl
  simp only [Instr.step,TState.val,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at run
  obtain ⟨m,hm,_,rfl,_,run⟩ := run
  have answer : (S).regs r = some m := by
    rw [keep r (by simp),frame r (by simpa [Instr.dsts] using ne.symm)]; exact hm
  have bit : (S).regs f = some (m.testBit 64).toNat := by
    rw [keep f (by simp),← run]; simp [TState.set,TState.adv]
  have yes : m.testBit 64 = true := by
    cases e : m.testBit 64
    · simp [Guard.eval,TState.val,bit,e] at on
    rfl
  refine Barriers.Operands.existsStep (c := ()) ?_
  obtain ⟨p,l⟩ := fld
  simp [Instr.step,TState.val,answer,yes,guard]

theorem committed (clean : ∀ j ≤ k, ((v.run t).st j).fault = false) {x : Src Nat} {cm : Option (Src Nat)} {xs : List (Src Nat)} (known : Project.Defined.uses (.commit x cm) = some xs)
    (args : (xs.mapM ((S).val Eₜ)).isSome) (role : (S).pc = 997 → View.assigned t .mma)
    (site : program.body[(S).pc]? = some (g,.commit x cm)) : Can Eₜ (S) (.commit x cm) := by
  have line := List.all_eq_true.mp codes.1 _ (List.mk_mem_zipIdx_iff_getElem?.2 site)
  dsimp only at line
  split at line <;> rename_i eq
  rotate_left
  · cases line
  · exact (eq _ _ rfl).elim
  cases eq
  rename_i d
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at line
  rcases line with ⟨pc,rfl⟩|⟨pc,rfl⟩
  · exact Access.committed (u := t.1) h (v.run t) (v.start t) live site
      (Iterations.Mma.multicast v (role pc) live (by omega) (by omega)) (Nat.lt_of_le_of_lt Nat.and_le_right (by decide))
  have coords := Tile.placed v live (t := t) (by omega) (by omega)
  obtain ⟨tab,at_,-,has⟩ := Defined.known v live good clean site
  have sure := codes.2.2
  rw [← pc,at_] at sure
  obtain ⟨n,hn⟩ := Option.isSome_iff_exists.mp (has.1 16 sure)
  let ρ : Valuation := fun x => if x = windowVar then (Eₜ).window else ((S).regs x).getD 0
  have val := resolve.sound (e := Eₜ) (x := v.run t) (ρ := ρ) (by rw [v.start]; rfl) live good
    (Traffic.config h (u := t.1) (t := t.2)).small (ite_eq_left rfl) pc (fun r hr => by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl|rfl|rfl <;> simp [ρ,windowVar,coords.1,coords.2,hn]) 712 mask codes.2.1
  exact Access.committed (u := t.1) h (v.run t) (v.start t) live site val
    (masks (Output.spot ℓ t.1).1 (Nat.mod_lt _ (by decide)) (Output.spot ℓ t.1).2 (Nat.mod_lt _ (by decide)) n ρ
      (by simp [ρ,windowVar,coords.1]) (by simp [ρ,windowVar,coords.2]) (by simp [ρ,windowVar,hn]))

end Lachesis.Gemm.Defined
