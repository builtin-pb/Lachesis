import Kernels.GemmFp4.Barrier
import Kernels.GemmFp4.Pair

/-! # Warp calls on the pair's allocator -/
namespace Lachesis.GemmFp4
open Front Static
open Flow (State Can Took)
set_option maxHeartbeats 2500000
set_option maxRecDepth 40000

variable {ℓ : KLaunch} {d : KDecoded} {t : Thread ℓ} {s z : State} {r : StepOut Loc}
  {issued : Thread ℓ → List (StepOut Loc)} {n bound : Nat} {env : Env Reg Loc}

theorem checked_offer (same : Agreed issued t bound) (lt : n < bound)
    (read : (issued t)[n]? = some r) {k j : Nat} {l : Loc} {o : Offer} {ins : Offers}
    (met : (r.own[k]?.bind (·[j]?)) = some (.meet l o ins)) (here : o.site = s.pc) :
    (MeetOk s ins && ArgOk o.arg ins) = true := by
  have seen : ownAt issued t n k j = some (.meet l o ins) := by rw [ownAt,read]; exact met
  have agree := same _ lt k j _ _ _ seen
  simp only [Bool.and_eq_true,MeetOk,ArgOk,Offers.all,List.all_eq_true,List.mem_finRange,true_implies]
  constructor <;> intro q <;> cases e : ins q with
    | none => rfl
    | some y =>
      obtain ⟨site,cmp⟩ := agree q y e
      first
        | exact beq_iff_eq.mpr (site.symm.trans here)
        | exact beq_iff_eq.mpr cmp.symm

private theorem placed {la : Loc} (ha : env.alloc = some la)
    (space : (env.span 0 tmemLanes (unitCols * 16)).isSome) :
    Can env s (.dealloc (.imm 0) (.imm 512)) ∧ Can env s .relinquish := by
  obtain ⟨cs,eq⟩ := Option.isSome_iff_exists.mp space
  constructor <;> apply GemmFp4.issued <;> cases h : env.leads <;>
    simp only [Instr.step,tcStep,ha,show nUnits 512 = some 16 by rfl,eq,h,ite_true,Bool.false_eq_true,ite_false,
      meetStep,Instr.mask,TState.val,Option.bind_eq_bind,Option.bind_some,Option.pure_def,
      show full % 2^32 = full by rfl,full_names,guard,Option.isSome_some]

private theorem managed_line {i k p : Nat} {x : Nat → Nat} (h : Contract ℓ text.program)
    (is : manages (call ℓ (rank t) t.2.val (pair t) i k x p)) :
    Can ((ℓ.prog text.program).env t) s (call ℓ (rank t) t.2.val (pair t) i k x p) := by
  have ops := placed (s := s) (env := (ℓ.prog text.program).env t)
    (la := if text.program.paired then .alloc (evenCta ℓ.clusters t.1) 2 else .alloc t.1 1)
    rfl (by
      change ((ℓ.env text.program t.1 t.2).span 0 128 512).isSome
      rw [locate_span _ _ _ _ (by decide) (by decide)]; rfl)
  revert is
  by_lines intro is; try contradiction
  all_goals first | exact h.grant | exact ops.1 | exact ops.2

private theorem manage_result {i : Instr Reg} (same : Agreed issued t bound) (lt : n < bound)
    (read : (issued t)[n]? = some r) (is : manages i)
    (took : Took ((ℓ.prog d).env t) s i r z) :
    r.fails = false ∧ z.regs = s.regs := by
  obtain ⟨told,pick,step⟩ := took
  cases i <;> try contradiction
  all_goals
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at step
    cases_type* Exists And
    obtain ⟨st,eq,yes|no⟩ := tcStep_cases ‹_›
    · obtain ⟨_,rfl,rfl⟩ := yes
      refine ⟨?_,rfl⟩
      split_ifs at eq <;> simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at eq
      all_goals
        try cases_type* Exists And
        subst_vars
        simp [StepOut.fails,syncEvs,meetEv,Env.peerWait]
    · obtain ⟨fail,rfl,_⟩ := no
      have agree := checked_offer (s := s) (k := 0) (j := 0) same lt read rfl rfl
      exact (Bool.noConfusion (fail.symm.trans agree))

theorem allocated {c : Slot} {rs : List (StepOut Loc)}
    {x : Flow.Tape ((ℓ.prog text.program).env t) rs}
    (h : Contract ℓ text.program)
    (same : Agreed issued t rs.length)
    (sub : rs <+: issued t)
    {i : Instr Reg} (table : callAt t c.spot (data (x.st n)) = i)
    (took : ∀ r, rs[n]? = some r → Took ((ℓ.prog text.program).env t) (x.st n) i r (x.st (n+1)))
    (is : manages i) :
    (∃ r z, Took ((ℓ.prog text.program).env t) (x.st n) i r z) ∧
      ∀ r, rs[n]? = some r → r.fails = false ∧ (x.st (n+1)).regs = (x.st n).regs := by
  have check : manages (callAt t c.spot (data (x.st n))) := table.symm ▸ is
  have can := managed_line (s := x.st n) h check
  rw [← table] at took ⊢
  obtain ⟨told,pick,r,z,step⟩ := can
  refine ⟨⟨r,z,told,pick,step⟩,fun r read => ?_⟩
  have small := (List.getElem?_eq_some_iff.mp read).choose
  obtain ⟨_,eq⟩ := sub
  have here : (issued t)[n]? = rs[n]? := by rw [← eq,List.getElem?_append_left small]
  exact manage_result same small (here.trans read) check (took _ read)

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.allocated
