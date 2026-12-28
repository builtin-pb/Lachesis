import Kernels.GemmFp4.Dependent
import Proofs.Kit.Flow.Tape
import Proofs.Kit.Warp.LaneStep
import Proofs.Kit.Events
import Proofs.Kit.StepFacts

/-! # In a stream the first load of an operand follows the grid wait

The front end inserts two more instructions at the end for launches that also have non-overlapping
prerequisites. They execute first. The proof covers both entry points and every branch direction. -/

namespace Lachesis.GemmFp4
open Front Warp

/-- Instructions other than branches and the grid wait found on the way to the wait.
Only loads of parameters occur here. Prefetching a tensor map does not load its tensor. -/
private def setup : Instr Reg → Bool
  | .alu .. | .ld _ (.sp .param) .. | .cluArrive .. | .cluWait | .elect .. | .fence ..
  | .mbInit .. | .prefetchMap .. | .shfl .. | .asyncWait .start => true
  | _ => false

private def early (pc : Nat) : Bool := pc ≤ 147 || pc == 894 || pc == 895

private def checked (pc : Nat) (g : Guard Reg) (i : Instr Reg) : Bool :=
  match i with
  | .bra t => early t && (g.isNone || early (pc+1))
  | .asyncWait .grid => g.isNone
  | i => setup i && early (pc+1)

private def check (code : List Flow.Line) : Bool :=
  (List.range 148 ++ [894,895]).all fun pc => code[pc]?.all fun (g,i) => checked pc g i

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem prefix_ok : check dependentText.program.body ∧
    check (dependentText.program.body ++ [(none,.asyncWait .start),(none,.bra 0)]) ∧
    dependentText.program.body.length = 894 := by decide +kernel

private theorem early_line {code : List Flow.Line} {pc : Nat} {g : Guard Reg} {i : Instr Reg}
    (h : check code) (p : early pc) (at_ : code[pc]? = some (g,i)) : checked pc g i := by
  have mem : pc ∈ List.range 148 ++ [894,895] := by
    simp only [early,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at p
    simp only [List.mem_append,List.mem_range,List.mem_cons,List.not_mem_nil,or_false]
    omega
  simpa only [at_,Option.all_some] using List.all_eq_true.mp h pc mem

variable {L : Type} [DecidableEq L] {e : Env Reg L} {s u : TState Reg} {r : StepOut L}

private theorem progress (h : check e.code) (p : early s.pc) (v : Valid e s r u) (ok : r.fails = false) :
    early u.pc ∨ r = ⟨[[.asyncWait .grid]], []⟩ := by
  obtain ⟨g,i,at_,facts⟩ := stepFacts v
  have pc := facts.pc ok
  have allowed := early_line h p at_
  by_cases wait : i = .asyncWait .grid
  · subst i
    have : g = none := by simpa [checked] using allowed
    subst g
    rw [Valid,at_] at v
    obtain ⟨told,pick,step⟩ := v
    change some ((⟨[[.asyncWait .grid]],[]⟩ : StepOut L),s.adv) = some (r,u) at step
    cases step
    exact Or.inr rfl
  left
  by_cases bra : ∃ t, i = .bra t
  · obtain ⟨t,rfl⟩ := bra
    simp only [checked,Bool.and_eq_true,Bool.or_eq_true] at allowed
    cases ge : g.eval e s with
    | none => simp [nextPc,ge] at pc
    | some b =>
      cases b <;> simp [nextPc,ge] at pc
      · rw [← pc]
        exact allowed.2.resolve_left fun absent => by
          have : g = none := by simpa using absent
          subst g
          cases ge
      · rw [← pc]; exact allowed.1
  have reg : setup i = true ∧ early (s.pc + 1) = true := by
    unfold checked at allowed
    split at allowed
    · exact False.elim (bra ⟨_,rfl⟩)
    · exact False.elim (wait rfl)
    · simpa only [Bool.and_eq_true] using allowed
  have advance : nextPc e s g i = (g.eval e s).map (fun _ => s.pc + 1) := by
    have hi := reg.1
    cases i <;> try contradiction
    all_goals unfold nextPc
    all_goals cases h' : g.eval e s with
    | none => rfl
    | some b => cases b <;> rfl
  rw [advance] at pc
  obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp pc
  rw [← eq]; exact reg.2

variable {rs : List (StepOut L)} {n : Nat}

private theorem reached (h : check e.code) (start : early e.entry) (x : Flow.Tape e rs)
    (ok : ∀ r ∈ rs, r.fails = false) (hn : n ≤ rs.length) :
    early (x.st n).pc ∨ ∃ m < n, rs[m]? = some ⟨[[.asyncWait .grid]], []⟩ := by
  induction n with
  | zero => rw [x.start]; exact Or.inl start
  | succ n ih =>
    rcases ih (by omega) with b | ⟨m,hm,hr⟩
    · have at_ := List.getElem?_eq_getElem (show n < rs.length from hn)
      rcases progress h b (x.step at_) (ok _ (List.getElem_mem _)) with a | w
      · exact Or.inl a
      · exact Or.inr ⟨n,by omega,by rw [at_,w]⟩
    · exact Or.inr ⟨m,by omega,hr⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
/-- In any stream, if the thread reaches a global load or a bulk copy, there is an earlier
grid wait. In the model, this wait requires every in-flight prerequisite to have ended. -/
theorem waits_for_inputs {S : Launches} {runs} {E : Type}
    {G : Exec (ids ((k : Fin S.launches.length) × (Fin S.launches[k].ℓ.nctas × Fin S.launches[k].ℓ.nthreads))
      (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host) E}
    (exec : S.prog.Executes runs G) (ok : ¬G.Failed)
    (t : (k : Fin S.launches.length) × (Fin S.launches[k].ℓ.nctas × Fin S.launches[k].ℓ.nthreads))
    (program : decodeKernelText text none true = .ok S.launches[t.1].d)
    (x : Flow.Tape (S.prog.env t) (runs t)) {j : Nat} (hj : j ≤ (runs t).length)
    {g i} (line : (S.prog.env t).code[(x.st j).pc]? = some (g,i))
    (load : (match i with | .ld _ (.sp .global) .. | .cpBulk .. => true | _ => false) = true) :
    ∃ m < j, ∃ w, G.ev w = .own t (t,m) 0 (.asyncWait .grid) ∧
      (∀ t', G.InFlight t' t → G.WaitsFor w t') ∧
      ∀ y k op, G.ev y = .own t (t,j) k op → G.po w y := by
  have h : dependentText.program = S.launches[t.1].d := Except.ok.inj (dependentText.decoded.symm.trans program)
  have check' : check (S.prog.env t).code ∧ early (S.prog.env t).entry := by
    obtain ⟨p,c,u⟩ := t
    dsimp only [Launches.prog] at h ⊢
    split
    · change check S.launches[p].d.body ∧ early 0
      rw [← h]; exact ⟨prefix_ok.1,rfl⟩
    · change check (S.launches[p].d.body ++ [(none,.asyncWait .start),(none,.bra 0)]) ∧ early S.launches[p].d.body.length
      rw [← h,prefix_ok.2.2]; exact ⟨prefix_ok.2.1,rfl⟩
  rcases reached check'.1 check'.2 x (exec.quiet ok t) hj with b | ⟨m,hm,w⟩
  · have inside := early_line check'.1 b line
    split at load <;> first | (cases load; done) | simp [checked,setup] at inside
  have ev : ownAt runs t m 0 0 = some (.asyncWait .grid) := by rw [ownAt,w]; rfl
  obtain ⟨w,hw⟩ := exec.own_event ev
  refine ⟨m,hm,w,hw,fun t' h' => ⟨t,by rw [Exec.thOf,hw],.inr ⟨⟨_,_,_,hw⟩,h'⟩⟩,?_⟩
  obtain ⟨_,_,_,_,ro,_⟩ := exec
  exact fun _ _ _ hy => ⟨t,(t,m),(t,j),_,_,_,_,hw,hy,.inl (by rw [ro]; exact ⟨rfl,hm⟩)⟩

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.waits_for_inputs
