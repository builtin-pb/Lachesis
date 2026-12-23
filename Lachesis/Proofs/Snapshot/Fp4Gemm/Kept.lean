import Proofs.Snapshot.Fp4Gemm.Order
import Proofs.Snapshot.Fp4Gemm.Static.Kept

/-! # What a thread keeps along its tape

Beside registers a thread holds the cache policies it may use and its count of the cluster barrier's halves. On a tape both are
known at every slot. -/
namespace Lachesis.Fp4
open Front Static Project Warp
open Flow (Term Valuation State)

variable {ℓ : KLaunch} {t : Thread ℓ} {win : Bool}

def isHalf {R : Type} : Instr R → Bool | .cluArrive _ | .cluWait => true | _ => false

/-- A half of the cluster barrier. -/
def half (c : Slot) : Bool := c.op.any isHalf

/-- The halves a tape passes before its `m`-th slot. -/
def rounds (τ : List Slot) (m : Nat) : Nat := (τ.take m).countP half

theorem rounds_succ {τ : List Slot} {m : Nat} {c : Slot} (h : τ[m]? = some c) : rounds τ (m+1) = rounds τ m + (half c).toNat := by
  rw [rounds,List.take_add_one,h,List.countP_append,rounds]
  cases e : half c <;> simp [e]

section
set_option maxRecDepth 100000
theorem plain_lines : (program.body.all fun l => plain l.2) = true := by by_reduction
/-- Register 176 holds the policy that line 189 makes. -/
theorem only189 : (program.body.zipIdx.all fun (l,p) => p == 189 || !(Instr.dsts l.2).contains 176) = true := by by_reduction

theorem Role.Ok.makes {r : Role} (ok : r.Ok) : (r.legs.logs.all fun l => l.log.all fun a => a.pc != 189 || a.op.isSome) = true := by
  by_roles ok
end

theorem call_plain (rank tid z i k p : Nat) (x : Nat → Nat) : plain (call ℓ rank tid z i k x p) := by
  by_lines rfl

theorem call_half {c : Slot} {s : State} {i : Instr Nat} (h : c.call s = some i) : Project.Defined.halves i = (half c).toNat := by
  obtain ⟨j,hj,h⟩ := Option.bind_eq_some_iff.mp h
  simp only [half,hj,Option.any_some]
  unfold made at h
  revert h
  fun_cases carry (Term.eval c.ρ) (shut c.ρ s) j <;> intro h <;>
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,reduceCtorEq] at h
  all_goals (try cases_type* And Exists); (try subst_vars)
  all_goals rfl

/-- What a thread holds at its `m`-th slot. -/
structure Holds' (τ : List Slot) (m : Nat) (s : State) : Prop where
  policies : ∀ p ∈ cachePolicies, p ∈ s.policies
  clu : s.clu = rounds τ m
  made : (∃ m' < m, ∃ c : Slot, τ[m']? = some c ∧ c.spot.pc = 189) → ∃ n, s.regs 176 = some n ∧ n % 2^64 ∈ s.policies

theorem holds (n : Reckoned) (h : Host ℓ) {rs : List (StepOut Loc)} (x : Trace ((ℓ.prog program).env t) rs)
    (start : x.st 0 = ((ℓ.prog program).env t).start)
    (on : ∀ m (c : Slot), (tape t win)[m]? = some c → (∀ m' < m, ∀ a : Slot, (tape t win)[m']? = some a → a.Good x m') →
      c.At ((ℓ.prog program).env t) (x.st m)) {m : Nat} (le : m ≤ (tape t win).length)
    (prior : ∀ m' < m, ∀ a : Slot, (tape t win)[m']? = some a → a.Good x m') : Holds' (tape t win) m (x.st m) := by
  induction m with
  | zero => rw [start]; exact ⟨fun _ h => h,rfl,fun ⟨_,h,_⟩ => by omega⟩
  | succ m ih =>
    obtain ⟨c,hc⟩ : ∃ c, (tape t win)[m]? = some c := ⟨_,List.getElem?_eq_getElem (by omega)⟩
    have pre : ∀ m' < m, ∀ a : Slot, (tape t win)[m']? = some a → a.Good x m' := fun m' h => prior m' (by omega)
    obtain ⟨p,cl,mk⟩ := ih (by omega) pre
    have at' := on m c hc pre
    obtain ⟨r,row,v,ok,-⟩ := prior m (by omega) c hc
    obtain ⟨_,g,i₀,site,facts⟩ := stepFacts v
    have line := List.all_eq_true.mp plain_lines _ (List.mem_of_getElem? (show program.body[(x.st m).pc]? = some (g,i₀) from site))
    have own := List.all_eq_true.mp only189 ((g,i₀),(x.st m).pc) (List.mk_mem_zipIdx_iff_getElem?.2 site)
    simp only [Bool.or_eq_true,beq_iff_eq,Bool.not_eq_true'] at own
    rw [at'.1] at own
    have old (ne : c.spot.pc ≠ 189) (grow : ∀ p ∈ (x.st m).policies, p ∈ (x.st (m+1)).policies) :
        (∃ m' < m+1, ∃ c : Slot, (tape t win)[m']? = some c ∧ c.spot.pc = 189) →
          ∃ n, (x.st (m+1)).regs 176 = some n ∧ n % 2^64 ∈ (x.st (m+1)).policies := by
      rintro ⟨m',lt,c',hc',pc⟩
      have : m' ≠ m := by rintro rfl; cases hc.symm.trans hc'; exact ne pc
      obtain ⟨n₀,hn,mem⟩ := mk ⟨m',by omega,c',hc',pc⟩
      have out : 176 ∉ Instr.dsts i₀ := by
        simpa using own.resolve_left ne
      exact ⟨n₀,by rw [facts.regs ok _ out]; exact hn,grow _ mem⟩
    rcases at'.steps v with ⟨none',_,rfl⟩ | ⟨i,hi,run⟩
    · have no : c.op = none := by
        rcases tape_call n h (List.mem_of_getElem? hc) with no | yes
        · exact no
        · rw [yes] at none'; cases none'
      obtain ⟨a,b⟩ := quiet_keeps site line v ok
      refine ⟨fun q hq => a _ (p q hq),by rw [b,cl,rounds_succ hc]; simp [half,no],old ?_ a⟩
      intro pc
      obtain ⟨l,hl,a,ha,op,line⟩ := tape_leg (List.mem_of_getElem? hc)
      have := List.all_eq_true.mp (List.all_eq_true.mp (Host.kind_role t win).makes l hl) a ha
      simp [← op,← line,no,pc] at this
    · have some' : c.op ≠ none := by rintro no; simp [Slot.call,no] at hi
      have eq := (tape_call n h (List.mem_of_getElem? hc)).resolve_left some'
      have pl : plain i := by
        obtain rfl := Option.some.inj (hi.symm.trans (eq (x.st m)))
        exact call_plain ..
      obtain ⟨a,b,d⟩ := keeps pl run
      refine ⟨fun q hq => a _ (p q hq),by rw [b ok,cl,rounds_succ hc,call_half hi],?_⟩
      by_cases it : c.spot.pc = 189
      · intro _
        obtain rfl := Option.some.inj (hi.symm.trans (eq (x.st m)))
        refine d 176 (.imm 1065353216) ?_
        rw [callAt,it]; rfl
      · exact old it a

end Lachesis.Fp4
