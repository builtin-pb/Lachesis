import Proofs.Kit.Flow.Simulation
import Proofs.Kit.Warp.Lanes

/-!
# Every path between two classes of instructions crosses a third

A forward pass propagates a single bit down explicit successors.
Check closure and exclusion of the destination independently of the
pass. Directions and reachability from entry are irrelevant.
-/

namespace Lachesis.Flow

structure Between where
  source : Line → Bool
  via : Line → Bool
  dest : Line → Bool

namespace Between

variable (b : Between) (code : List Line)

private def pass (dirty : Std.HashSet Nat) :=
  Id.run do
    let mut d := dirty
    for (line,p) in code.zipIdx do
      if b.source line || (d.contains p && !b.via line) then
        for q in Warp.succs p line.1 line.2 do d := d.insert q
    return d

private def infer : Nat → Std.HashSet Nat → Std.HashSet Nat
  | 0, d => d
  | n+1, d =>
    let next := b.pass code d
    if d.size == next.size then next else infer n next

def check : Bool :=
  let d := b.infer code (code.length+1) ∅
  code.zipIdx.all fun (line,p) =>
    (!(b.dest line && d.contains p)) &&
      (!(b.source line || (d.contains p && !b.via line)) ||
        (Warp.succs p line.1 line.2).all d.contains)

variable {b code} {L : Type} [DecidableEq L] {e : Env Nat L}
  {rs : List (StepOut L)} {x : Tape e rs} {m n : Nat} {g g' : Guard Nat} {i i' : Instr Nat}

theorem sound (ok : b.check e.code)
    (first : e.code[(x.st m).pc]? = some (g,i)) (source : b.source (g,i))
    (last : e.code[(x.st n).pc]? = some (g',i')) (dest : b.dest (g',i'))
    (lt : m < n) (stop : n < rs.length) :
    ∃ j, m < j ∧ j < n ∧ ∃ u, e.code[(x.st j).pc]? = some u ∧ b.via u := by
  let d := b.infer e.code (e.code.length+1) ∅
  have valid {p u} (line : e.code[p]? = some u) :
      (b.dest u → d.contains p = false) ∧
      (b.source u ∨ d.contains p ∧ b.via u = false →
        ∀ y ∈ Warp.succs p u.1 u.2, d.contains y) := by
    have member : (u,p) ∈ e.code.zipIdx := List.mem_zipIdx_iff_getElem?.mpr line
    have h := List.all_eq_true.mp ok _ member
    simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at h
    constructor
    · intro yes
      simpa [yes,d] using h.1
    intro prev
    rcases h.2 with no | all
    · exact (Bool.false_ne_true (no.symm.trans (by simpa [d] using prev))).elim
    exact List.all_eq_true.mp all
  by_contra! missing
  have marked (n' : Nat) (h1 : m < n') (h2 : n' ≤ n) : d.contains (x.st n').pc := by
    induction n' with
    | zero => omega
    | succ j ih =>
      have hj := h2.trans_lt stop
      obtain ⟨_,gp,ip,hp,facts⟩ := Warp.stepFacts (x.step (List.getElem?_eq_getElem (Nat.lt_of_succ_lt hj)))
      have propagate := (valid hp).2
      apply propagate
      · rcases (Nat.le_of_lt_succ h1).eq_or_lt with eq|prev
        · subst j; rw [first] at hp; cases hp; exact .inl source
        exact .inr ⟨ih prev (by omega),by simpa using missing _ prev h2 _ hp⟩
      rcases Warp.nextPc_mem (facts.pc (x.fault_free hj)) with edge|terminal
      · exact edge
      obtain ⟨_,_,_,hs,_⟩ := Warp.stepFacts (x.step (List.getElem?_eq_getElem hj))
      simp [terminal] at hs
  exact Bool.false_ne_true (((valid last).1 dest).symm.trans (marked n lt le_rfl))

end Between
end Lachesis.Flow

namespace Lachesis.Flow.Barriers

/-- Any earlier named barrier, even one whose ID was dynamic.
An instruction guard on the fence would require a separate proof. -/
def beforeCommit : Between where
  source x := x.2 matches .bar ..
  via x := x matches (none,.fence .tcAfter)
  dest x := x.2 matches .commit ..

end Lachesis.Flow.Barriers

/-!
## Recover the preceding operation at every dynamic visit

The successor set used in the check includes jumps from dead code.
No assumption that the current instruction was reached by fallthrough.
-/

namespace Lachesis.Flow

def adjacent (body : List Line) (start : Nat) (target prior : Line → Bool) :=
  let lines := body.toArray
  !lines[start]?.any target && body.zipIdx.all fun ((g,i),pc) =>
    prior (g,i) || (Warp.succs pc g i).all fun q => !lines[q]?.any target

theorem previous {L : Type} [DecidableEq L] {e : Env Nat L} {rs : List (StepOut L)}
    {x : Tape e rs} {target prior : Line → Bool}
    (ok : adjacent e.code e.start.pc target prior)
    {j : Nat} {line : Line} (lt : j < rs.length)
    (atJ : e.code[(x.st j).pc]? = some line) (hit : target line) :
    ∃ m, j = m+1 ∧ ∃ g i, e.code[(x.st m).pc]? = some (g,i) ∧ prior (g,i) := by
  simp only [adjacent,List.getElem?_toArray,Bool.and_eq_true,List.all_eq_true] at ok
  cases j with
  | zero =>
    rw [x.start] at atJ
    have := ok.1
    simp [atJ,hit] at this
  | succ j =>
    have live := x.fault_free lt
    obtain ⟨_,g,i,line',facts⟩ := Warp.stepFacts (x.step (List.getElem?_eq_getElem (Nat.lt_of_succ_lt lt)))
    refine ⟨j,rfl,g,i,line',?_⟩
    apply (Bool.or_eq_true_iff.mp (ok.2 _ (List.mk_mem_zipIdx_iff_getElem?.mpr line'))).resolve_right
    intro no
    rcases Warp.nextPc_mem (facts.pc live) with edge|term
    · have := List.all_eq_true.mp no _ edge
      simp [atJ,hit] at this
    simp [term] at atJ

end Lachesis.Flow

/-!
## No further visit to a target after a cleared predicate

Follow both successors of every branch except when execution would
require a known zero flag to be set. Reject if a reachable instruction
can change that flag, or the candidate set of PCs fails to close.
-/

namespace Lachesis.Flow

structure Exclusion where
  flag : Nat
  start : Nat
  target : Line → Bool

namespace Exclusion

variable (x : Exclusion)

def next (pc : Nat) (g : Guard Nat) (i : Instr Nat) :=
  if g = some (x.flag,true) then [pc+1] else Warp.succs pc g i

def guess (body : List Line) : Std.HashSet Nat := Id.run do
  let mut reach := (∅ : Std.HashSet Nat).insert x.start
  for ((g,i),pc) in body.zipIdx do
    if reach.contains pc then
      for q in x.next pc g i do reach := reach.insert q
  return reach

def check (body : List Line) :=
  let seen := x.guess body
  seen.contains x.start && body.zipIdx.all fun ((g,i),pc) =>
    !seen.contains pc ||
      (!x.target (g,i) && !(Instr.dsts i).contains x.flag && (x.next pc g i).all seen.contains)

variable {x} {L : Type} [DecidableEq L] {e : Env Nat L} {rs : List (StepOut L)} {t : Tape e rs}

theorem safe (ok : x.check e.code) {i j : Nat}
    (pc : (t.st i).pc = x.start) (value : (t.st i).regs x.flag = some 0)
    {line} (atJ : e.code[(t.st j).pc]? = some line) (bad : x.target line)
    (ij : i ≤ j) (lt : j < rs.length) : False := by
  let seen := x.guess e.code
  have reach {pc g i} (hit : e.code[pc]? = some (g,i)) (mem : seen.contains pc) :
      x.target (g,i) = false ∧ x.flag ∉ Instr.dsts i ∧ ∀ q ∈ x.next pc g i, seen.contains q := by
    obtain ⟨_,h⟩ := Bool.and_eq_true_iff.mp ok
    have atP := List.all_eq_true.mp h _ (List.mk_mem_zipIdx_iff_getElem?.mpr hit)
    change ( !seen.contains pc ||
        (!x.target (g,i) && !(Instr.dsts i).contains x.flag && (x.next pc g i).all seen.contains)) = true at atP
    simpa [mem,List.all_eq_true,and_assoc] using atP
  have inside (n) (le : i ≤ n) (stop : n ≤ j) :
      seen.contains (t.st n).pc ∧ (t.st n).regs x.flag = some 0 := by
    induction n,le using Nat.le_induction with
    | base => exact ⟨pc.symm ▸ (Bool.and_eq_true_iff.mp ok).1,value⟩
    | succ n _ ih =>
      have bound := stop.trans_lt lt
      have live := t.fault_free bound
      obtain ⟨mem,hz⟩ := ih (by omega)
      obtain ⟨_,g,k,line,facts⟩ := Warp.stepFacts (t.step (List.getElem?_eq_getElem (Nat.lt_of_succ_lt bound)))
      obtain ⟨_,same,closed⟩ := reach line mem
      refine ⟨closed _ ?_,(facts.regs live _ same).trans hz⟩
      have step := facts.pc live
      unfold next
      split
      · subst g
        simp [Warp.nextPc,Guard.eval,TState.val,hz] at step
        simpa [eq_comm] using step
      rcases Warp.nextPc_mem step with edge|terminal
      · exact edge
      obtain ⟨_,_,_,lookup,_⟩ := Warp.stepFacts (t.step (List.getElem?_eq_getElem bound))
      simp [terminal] at lookup
  obtain ⟨g,k⟩ := line
  exact Bool.false_ne_true ((reach atJ (inside j ij le_rfl).1).1.symm.trans bad)

end Exclusion

end Lachesis.Flow
