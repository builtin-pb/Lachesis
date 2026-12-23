import Proofs.Kit.Value.Registers.Path

/-!
# Following a saved word over branches

Every successor stays inside the checked region or lands on one of
its exits. A register carrying the word may change at an unconditional
move. The caller identifies the exit actually taken.
-/

namespace Lachesis.Flow.Tape

open Lachesis.Warp

variable {L : Type} {e : Env Nat L} {rs : List (StepOut L)} {x : Tape e rs}
  {i j a b v : Nat} {inside stop : Nat → Bool} {reg : Nat → List Nat}

def routes (code : List Line) (inside stop : Nat → Bool) (reg : Nat → List Nat) : Bool :=
  code.zipIdx.all fun (l,p) => !inside p || (succs p l.1 l.2).all fun q =>
    (inside q || stop q) &&
    ((reg q).all fun dst => (reg p).any fun src =>
      (src == dst && !(Instr.dsts l.2).contains dst) || l == (none,.alu .mov dst [.reg src]))

private theorem moves (h : i+1 < rs.length)
    (hl : e.code[(x.st i).pc]? = some (none,.alu .mov b [.reg a]))
    (ha : (x.st i).regs a = some v) : (x.st (i+1)).regs b = some v := by
  obtain ⟨_,step⟩ := took hl rfl (x.fault_free (Nat.lt_of_succ_lt h))
    (x.step (List.getElem?_eq_getElem (Nat.lt_of_succ_lt h)))
  simp only [Instr.step,List.mapM_cons,List.mapM_nil,TState.val,ha,Option.bind_eq_bind,
    Option.bind_some,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨⟨⟩,hg,_,eq⟩ := step
  rw [← eq]
  simp [TState.adv,TState.set,Origin.determined rfl ((Option.guard_eq_some' _).mp hg).2]

theorem transport (x : Tape e rs) (hc : routes e.code inside stop reg)
    (hi : i ≤ j) (hj : j < rs.length) (ha : inside (x.st i).pc)
    (before : ∀ k, i < k → k < j → ¬stop (x.st k).pc)
    (value : ∀ r ∈ reg (x.st i).pc, (x.st i).regs r = some v) :
    (inside (x.st j).pc ∨ stop (x.st j).pc) ∧
    ∀ r ∈ reg (x.st j).pc, (x.st j).regs r = some v := by
  induction j, hi using Nat.le_induction with
  | base => exact ⟨.inl ha,value⟩
  | succ j h ij =>
    obtain ⟨hin,hv⟩ := ij (Nat.lt_of_succ_lt hj) (fun k hk hkj => before k hk (by omega))
    have yes : inside (x.st j).pc := by
      rcases h.eq_or_lt with rfl|hlt
      · exact ha
      exact hin.resolve_right (before j hlt (by omega))
    obtain ⟨g,z,line,step,_,kept⟩ := x.next hj
    have test := List.all_eq_true.mp hc _ (List.mk_mem_zipIdx_iff_getElem?.mpr line)
    simp only [yes,Bool.not_true,Bool.false_or] at test
    have ok := List.all_eq_true.mp test _ step
    simp only [Bool.and_eq_true,Bool.or_eq_true] at ok
    refine ⟨ok.1,?_⟩
    intro r hr
    obtain ⟨s,hs,edge⟩ := List.any_eq_true.mp (List.all_eq_true.mp ok.2 r hr)
    simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at edge
    rcases edge with ⟨rfl,nw⟩ | copy
    · rw [kept _ (by simpa using nw)]
      exact hv _ hs
    rw [copy] at line
    exact moves hj line (hv s hs)

end Lachesis.Flow.Tape
