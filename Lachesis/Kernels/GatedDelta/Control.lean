import Kernels.GatedDelta.Code
import Proofs.Kit.StepFacts

/-!
# Control of a block

A step that succeeds advances, leaves, or repeats one of the bodies
below. The targets come from the decoded branches. Counting just those
repetitions suffices to bound all records, including silent steps and
all the successful waits recognized by the front end.
-/

namespace Lachesis.GatedDelta
open Front Warp Flow

inductive Role | inverse | state | first | second | loader | output
  deriving DecidableEq, Repr

def role (w : Nat) : Role :=
  if w < 4 then .inverse else if w < 8 then .state else if w = 8 then .first
  else if w = 9 then .loader else if w = 10 then .second else .output

/-- The loader has a second inner loop in the tail of its generated code. -/
inductive Loop
  | task (who : Role)
  | body (who : Role)
  | tail
  deriving DecidableEq, Repr

def Loop.test : Loop → Nat
  | .body .inverse => 2090 | .task .inverse => 2105
  | .body .state => 3744 | .task .state => 3871
  | .body .first => 4572 | .task .first => 4591
  | .body .second => 5274 | .task .second => 5293
  | .body .loader => 5737 | .tail => 6336 | .task .loader => 6357
  | .body .output => 7494 | .task .output => 7515

noncomputable def Loop.entry (l : Loop) : Nat :=
  match (line l.test).2 with | .bra j => j | _ => Site.length

namespace Site

def loops : List Loop :=
  [.inverse, .state, .first, .second, .loader, .output].flatMap
    (fun w : Role => [.body w, .task w]) ++ [.tail]

private def good (i : Nat) (l : Flow.Line) : Bool :=
  !(l.2 matches .tryCancel ..) &&
    (succs i l.1 l.2).all fun j =>
      Nat.blt i j || ((l.2 matches .bra _) && loops.any fun z => Nat.beq i z.test)

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
private theorem checked : (List.range length).all (fun i => good i (line i)) = true := by
  decide +kernel

theorem forward {p q : Nat} {g : Guard Nat} {i : Instr Nat}
    (hp : p < length) (hi : line p = (g, i)) (hq : q ∈ succs p g i) :
    p < q ∨ ∃ l : Loop, p = l.test ∧ q = l.entry := by
  have h := List.all_eq_true.mp checked p (List.mem_range.mpr hp)
  simp only [hi, good, Bool.and_eq_true] at h
  have h' := List.all_eq_true.mp h.2 q hq
  by_cases lt : p < q
  · exact .inl lt
  have nn : Nat.blt p q = false := Bool.eq_false_iff.mpr (fun z => lt (Nat.blt_eq.mp z))
  rw [nn, Bool.false_or] at h'
  rw [Bool.and_eq_true] at h'
  obtain ⟨br, any⟩ := h'
  obtain ⟨l, _, hl⟩ := List.any_eq_true.mp any
  have hl := Nat.beq_eq.mp hl
  right
  refine ⟨l, hl, ?_⟩
  rw [Loop.entry, ← hl, hi]
  cases i <;> try contradiction
  simp only [succs] at hq
  split at hq <;> simp at hq
  · exact hq
  · exact hq.resolve_right (by omega)

theorem plain {p : Nat} (hp : p < length) :
    ¬∃ a b c, (line p).2 = .tryCancel a b c := by
  have h := List.all_eq_true.mp checked p (List.mem_range.mpr hp)
  rintro ⟨a,b,c,he⟩
  simp [good, he] at h

end Site

namespace Setup
variable {k : KLaunch} {d : KDecoded} (h : Setup k d) (t : Thread k)
include h

theorem noCancel : (env k d t).NoCancel := by
  intro g a b c hm
  change (g, Instr.tryCancel a b c) ∈ d.body at hm
  rw [h.body] at hm
  obtain ⟨i, hi, he⟩ := List.mem_map.mp hm
  exact Site.plain (List.mem_range.mp hi) ⟨a,b,c,congrArg Prod.snd he⟩

theorem advances {s z : State} {r : Rec} (hv : Valid (env k d t) s r z) (hr : r.fails = false) :
    s.pc < z.pc ∨ ∃ l : Loop, s.pc = l.test ∧ z.pc = l.entry := by
  obtain ⟨g, i, hc, hf⟩ := stepFacts hv
  have lt := (List.getElem?_eq_some_iff.mp hc).1
  rcases nextPc_mem (hf.pc hr) with hq | e
  · rw [h.length t] at lt
    exact Site.forward lt (Option.some.inj ((h.code t (Nat.blt_eq.mpr lt)).symm.trans hc)) hq
  · exact .inl (e.symm ▸ lt)

end Setup
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Setup.advances
