import Proofs.Snapshot.Shared.Project.Interval

/-!
# Check a property on every possible control edge

The failed-step rule may always fall through. Only a meeting can
repeat the source PC by faulting, and exit goes to the code length.
-/
namespace Lachesis.Project
open Flow Warp

def edges (edge : Nat → Bool) (len p : Nat) (g : Guard Nat) (i : Instr Nat) : Bool :=
  edge (p+1) && (succs p g i).all edge &&
    (i.mask.isNone || edge p) && (!(i matches .exit) || edge len)

variable {L : Type} [DecidableEq L] {e : Env Nat L} {s z : State} {r : StepOut L}
  {g : Guard Nat} {i : Instr Nat} {test : Nat → Bool}

private theorem valid_edge (line : e.code[s.pc]? = some (g,i)) (v : Valid e s r z)
    (pass : edges test e.code.length s.pc g i) : test z.pc := by
  obtain ⟨_,_,_,site,step⟩ := stepFacts v
  cases site.symm.trans line
  simp only [edges,Bool.and_eq_true,Bool.or_eq_true,Option.isNone_iff_eq_none,List.all_eq_true] at pass
  obtain ⟨⟨⟨adv,branches⟩,repeatable⟩,done⟩ := pass
  cases hf : z.fault with
  | true =>
    obtain ⟨_,_,_,_,pc,mask,_⟩ := step_fault v hf
    cases pc.symm.trans line
    rw [fault_state v hf]
    exact repeatable.resolve_left (by intro eq; rw [eq] at mask; contradiction)
  | false =>
    have next := step.pc hf
    unfold nextPc at next
    split at next
    · rename_i k _ _
      exact branches _ (by simp [succs,Option.some.inj next]; split <;> simp)
    · simp only [Option.bind_eq_some_iff] at next
      obtain ⟨a,_,ha⟩ := next
      exact branches _ (by simp only [succs]; split <;> simp [List.mem_of_getElem? ha])
    · rw [← Option.some.inj next]
      exact done.resolve_left (by decide)
    · contradiction
    · rw [← Option.some.inj next]
      exact adv
    contradiction

theorem Issued.edge (issued : Issued e s r z) (line : e.code[s.pc]? = some (g,i))
    (pass : edges test e.code.length s.pc g i) : test z.pc := by
  rcases issued with v|⟨_,_,past⟩
  · exact valid_edge line v pass
  rcases past.2.1 with h|⟨a,_,_,same,v,h⟩
  · rw [h]
    exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp pass).1).1).1
  rw [h]
  exact valid_edge (by rwa [same]) v (by rwa [same])

end Lachesis.Project
