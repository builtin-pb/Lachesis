import Proofs.Snapshot.Fp8Gemm.Defined.Registers

/-! # The predicate that let a thread into a block

A block entered only by one conditional branch, or only by falling through it, tells the value of the branch's
predicate for as long as the thread stays in the block. -/
namespace Lachesis.Project.Defined
open Flow Warp

/-- Lines `lo` to `hi` are entered only at the branch `q` on register `r`, taken (`on`) or not. -/
def gated (code : List Line) (lo hi q r : Nat) (on : Bool) : Bool := decide (0 < lo) && code.zipIdx.all fun (l,p) =>
  (succs p l.1 l.2).all fun s => !decide (lo ≤ s ∧ s ≤ hi) ||
    decide (lo ≤ p ∧ p ≤ hi) && !(Instr.dsts l.2).contains r ||
    p == q && match l with
      | (some (r',true),.bra tgt) => r' == r && if on then s != q+1 else s != tgt
      | _ => false

variable {L : Type} [DecidableEq L] {e : Env Nat L} {rs : List (StepOut L)} {x : Trace e rs} {k lo hi q r : Nat} {on : Bool}

theorem gated.holds (cert : gated e.code lo hi q r on) (begin' : (x.st 0).pc = 0) (live : k ≤ rs.length)
    (good : ∀ j < k, Ready e (x.st j)) (clean : ∀ j ≤ k, (x.st j).fault = false)
    (low : lo ≤ (x.st k).pc) (high : (x.st k).pc ≤ hi) (small : hi < e.code.length) :
    ∃ n, (x.st k).regs r = some n ∧ (n ≠ 0 ↔ on = true) := by
  obtain ⟨pos,all⟩ := Bool.and_eq_true_iff.mp cert
  have pos := of_decide_eq_true pos
  induction k with
  | zero => omega
  | succ k ih =>
    have valid := (good k (Nat.lt_succ_self k)).valid (x.step (List.getElem?_eq_getElem (by omega : k < rs.length)))
    obtain ⟨start,g,i,site,facts⟩ := stepFacts valid
    have line := List.all_eq_true.mp all _ (List.mk_mem_zipIdx_iff_getElem?.2 site)
    have next := facts.pc (clean _ le_rfl)
    have mem := (nextPc_mem next).resolve_right (by omega)
    have here := List.all_eq_true.mp line _ mem
    rw [show decide (lo ≤ (x.st (k+1)).pc ∧ (x.st (k+1)).pc ≤ hi) = true from decide_eq_true ⟨low,high⟩,Bool.not_true,
      Bool.false_or,Bool.or_eq_true] at here
    rcases here with stay|enter
    · obtain ⟨inside,kept⟩ := Bool.and_eq_true_iff.mp stay
      have inside := of_decide_eq_true inside
      obtain ⟨n,hn,means⟩ := ih (by omega) (fun j lt => good j (by omega)) (fun j le => clean j (by omega)) inside.1 inside.2
      exact ⟨n,(facts.regs (clean _ le_rfl) _ (by simpa using kept)).trans hn,means⟩
    simp only [Bool.and_eq_true,beq_iff_eq] at enter
    obtain ⟨rfl,enter⟩ := enter
    split at enter <;> try cases enter
    rename_i r' tgt eq
    cases eq
    simp only [Bool.and_eq_true,beq_iff_eq] at enter
    obtain ⟨rfl,way⟩ := enter
    have same := facts.regs (clean _ le_rfl) r' (by simp [Instr.dsts])
    unfold nextPc at next
    cases val : (x.st k).regs r' with
    | none => simp [Guard.eval,TState.val,val] at next
    | some n =>
      refine ⟨n,same.trans val,?_⟩
      cases b : n != 0 <;> cases on <;> simp [Guard.eval,TState.val,val,b] at next way <;> simp at b
      · simp [b]
      · exact absurd next.symm way
      · exact absurd next.symm way
      simp [b]

end Lachesis.Project.Defined
