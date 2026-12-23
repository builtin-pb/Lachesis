import Proofs.Kit.Warp.Lanes
import Proofs.Kit.Barriers.Trace.Blocks

/-!
# Literal operands outside the phase trace

A proposed table lists triples (writer PC, register, value).
Check the resulting invariant at entry and on every control-flow edge.
Use the same transfer as the phase projection. There is no assumption
about forward control flow or the number of writers of a register.
-/

namespace Lachesis.Flow.Barriers

open Exec.Protocol

structure Literals where
  entries : List (Nat × Nat × Nat)
  deriving Repr

namespace Literals

variable (z : Literals)

def head (pc : Nat) : Head :=
  ⟨pc,(z.entries.filter (fun x => x.1 < pc)).map Prod.snd⟩

def lookup (inp : Inputs) (pc : Nat) (v : Src Nat) :=
  constant inp (z.head pc).resume v

def supported (p : Program) (pc : Nat) (i : Instr Nat) : Bool :=
  (i matches .alu ..) || p.sites[pc]?.any Site.active

def maintains (p : Program) (inp : Inputs) (pc : Nat) (g : Guard Nat) (i : Instr Nat)
    (d n : Nat) : Bool :=
  if d ∈ Instr.dsts i then
    g.isNone && supported p pc i &&
      (revise inp (z.head pc).resume pc i)[d]? == some (some (.lit n))
  else (z.head pc).constants.contains (d,n)

def check (p : Program) (inp : Inputs) (entry : Nat) :=
  (z.head entry).constants.isEmpty && p.code.toList.zipIdx.all fun ((g,i),pc) =>
    (Warp.succs pc g i).all fun q =>
      (z.head q).constants.all fun (d,n) => z.maintains p inp pc g i d n

variable {L : Type} [DecidableEq L] {e : Env Nat L} {inp : Inputs}
  {p : Program} {rs : List (StepOut L)} {x : Tape e rs} {j : Nat}

def TrueAt (s : State) : Prop :=
  ∀ d v, (d,v) ∈ (z.head s.pc).constants → s.regs d = some v

variable {z}

omit [DecidableEq L] in
theorem TrueAt.holds {s} (h : z.TrueAt s) :
    Holds (fun _ => 0) (z.head s.pc).resume s := resume_holds h

omit [DecidableEq L] in
theorem TrueAt.val {s a n} (h : z.TrueAt s) (hw : inp.window = e.window)
    (lit : z.lookup inp s.pc a = some n) : s.val e a = some n :=
  constant_eq hw h.holds lit

theorem sound (hc : p.code = e.code.toArray) (hw : inp.window = e.window)
    (checked : z.check p inp e.start.pc)
    (replies : ∀ k, k < rs.length → (x.st (k+1)).fault = false →
      ∀ {i a}, e.code[(x.st k).pc]? = some (none,i) → p.sites[(x.st k).pc]? = some a →
        a.active → Reply e inp (x.st k) i (x.st (k+1)))
    (hj : j < rs.length) : z.TrueAt (x.st j) := by
  simp only [check,hc,List.toList_toArray,Bool.and_eq_true,List.all_eq_true,
    List.isEmpty_iff] at checked
  induction j with
  | zero =>
    rw [x.start]
    exact fun d v h => by simp [checked.1] at h
  | succ j ih =>
    have lt := Nat.lt_of_succ_lt hj
    have live := x.fault_free hj
    have h := x.step (List.getElem?_eq_getElem lt)
    obtain ⟨ok,g,i,line,facts⟩ := Warp.stepFacts h
    rcases Warp.nextPc_mem (facts.pc live) with edge|terminal
    · intro d n hit
      have step := checked.2 _ (List.mk_mem_zipIdx_iff_getElem?.mpr line) _ edge (d,n) hit
      simp only [maintains] at step
      split at step
      · simp only [Bool.and_eq_true,Option.isNone_iff_eq_none,beq_iff_eq] at step
        obtain ⟨⟨rfl,allowed⟩,got⟩ := step
        have rep : Reply e inp (x.st j) i (x.st (j+1)) := by
          rcases Bool.or_eq_true_iff.mp allowed with alu|active
          · cases i <;> trivial
          simp only [Option.any_eq_true] at active
          obtain ⟨a,ha,act⟩ := active
          exact replies j lt live line ha act
        obtain ⟨v,value,eq⟩ := revise_holds hw (ih lt).holds (took line rfl ok h) rep (facts.regs live) got
        rw [fits_term,Term.eval] at eq
        exact eq ▸ value
      rw [facts.regs live d (by assumption)]
      exact ih lt d n (by simpa using step)
    obtain ⟨_,_,_,line',_⟩ := Warp.stepFacts (x.step (List.getElem?_eq_getElem hj))
    simp [terminal] at line'

end Literals

end Lachesis.Flow.Barriers

/-! ## Proposing a short table of constant operands

One backwards dependency sweep and one forward calculation. Either
can be replaced by another search, since the checker verifies every
binding on every incoming edge, including loop entries.
-/

namespace Lachesis.Flow.Barriers

namespace Literals

def suggest (p : Program) (inp : Inputs) (wanted : List (Src Nat)) : Literals := Id.run do
  let mut regs := wanted.foldl need ∅
  let code := p.code.toList.zipIdx
  for ((_,i),_) in code.reverse do
    if (Instr.dsts i).any regs.contains then
      regs := ((uses i).getD {}).inputs.foldl need regs
  let mut table : Literals := ⟨[]⟩
  for ((g,i),pc) in code do
    if g.isNone && supported p pc i then
      for d in Instr.dsts i do
        if regs.contains d then
          if let some (some (.lit n)) := (revise inp (table.head pc).resume pc i)[d]? then
            table := ⟨(pc,d,n) :: table.entries⟩
  return table

end Literals

end Lachesis.Flow.Barriers

/-! ## Literal values on arbitrary visits, including after loop back edges -/

namespace Lachesis.Flow.Barriers

open Exec.Protocol Front

variable {Q : Type} {s : Description Q} {ℓ : KLaunch} {d : KDecoded} {v : String} {finish : Q}
  {p : Program} {z : Literals} {win : Nat → Nat → Fin 32}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {t : Fin ℓ.nctas × Fin ℓ.nthreads} {i : Nat}

theorem Blocks.literals (h : Blocks s d ℓ v finish)
    (hr : (ℓ.prog d).Runs runs)
    (tape : ∀ u, Tape ((ℓ.prog d).env u) (runs u))
    (el : Warp.Elections ℓ d runs (fun t => t.2.val%32 == (win t.1 (t.2.val/32)).val))
    (code : p.code = d.body.toArray) (bc : broadcasts d p)
    (checked : z.check p (s.crew.memberAt (ℓ := ℓ) win t).inp ((ℓ.prog d).env t).start.pc)
    (lt : i < (runs t).length) : z.TrueAt ((tape t).st i) := by
  obtain ⟨elected,_,window,_⟩ := h.entry win t
  apply Literals.sound code window checked _ lt
  intro k hk live i a line site active
  exact reply (tape := tape) bc h.aligned hr.2.1 el elected (h.addressed win t).rank
    hk live line site active rfl

end Lachesis.Flow.Barriers

/-! ## Asking for operands at every static occurrence of a class of instructions -/

namespace Lachesis.Flow.Barriers

open Exec.Protocol Front

abbrev Queries := Instr Nat → List (Src Nat × Nat)

def asks (q : Queries) (p : Program) (inp : Inputs) (start : Nat) : Bool :=
  let wanted := p.code.toList.flatMap fun line => (q line.2).map Prod.fst
  let z := Literals.suggest p inp wanted
  z.check p inp start && p.code.toList.zipIdx.all fun ((_,i),pc) =>
    (q i).all fun (v,n) => z.lookup inp pc v == some n

def Observes {L : Type} {e : Env Nat L} {rs} (q : Queries) (x : Tape e rs) : Prop :=
  ∀ {j g i}, j < rs.length → e.code[(x.st j).pc]? = some (g,i) →
    ∀ v n, (v,n) ∈ q i → (x.st j).val e v = some n

variable {Q : Type} {s : Description Q} {ℓ : KLaunch} {d : KDecoded} {v : String} {finish : Q}
  {p : Program} {q : Queries} {win : Nat → Nat → Fin 32}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {t : Fin ℓ.nctas × Fin ℓ.nthreads}

theorem Blocks.observes (h : Blocks s d ℓ v finish)
    (hr : (ℓ.prog d).Runs runs)
    (tape : ∀ u, Tape ((ℓ.prog d).env u) (runs u))
    (el : Warp.Elections ℓ d runs (fun t => t.2.val%32 == (win t.1 (t.2.val/32)).val))
    (code : p.code = d.body.toArray) (bc : broadcasts d p)
    (checked : asks q p (s.crew.memberAt (ℓ := ℓ) win t).inp ((ℓ.prog d).env t).start.pc) :
    Observes q (tape t) := by
  intro j g i lt line a n hit
  obtain ⟨cert,look⟩ := Bool.and_eq_true_iff.mp checked
  simp only [List.all_eq_true,beq_iff_eq] at look
  apply (h.literals hr tape el code bc cert lt).val (h.entry win t).2.2.1
  apply look ((g,i),((tape t).st j).pc) _ (a,n) hit
  apply List.mk_mem_zipIdx_iff_getElem?.mpr
  rw [code,List.toList_toArray]
  exact line

end Lachesis.Flow.Barriers
