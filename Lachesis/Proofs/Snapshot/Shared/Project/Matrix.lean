import Proofs.Kit.Flow.Silent
import Proofs.Kit.Kit

/-!
# The record of a single or paired multiply

The issuing state fixes the sides and operand footprints. Each unit
retains its side index, including when another unit of the same
instruction is absent from a restricted execution.
-/
namespace Lachesis.Project
open Flow Front

variable {L : Type} {e : Env Nat L} {s z : State} {r : StepOut L}
  {k : MmaKind} {dst a b i en : Src Nat} {o : Nat} {aT : Option Nat}
  {ms : List (Src Nat)} {sc : Option ((Src Nat × Nat) × (Src Nat × Nat))}
  {x : Mma} {ss : List (Side L)} {u : List (Access L Nat .unit)} {h j : Nat}

structure MatrixUnit (e : Env Nat L) (x : Mma) (ss : List (Side L))
    (h : Nat) (u : List (Access L Nat .unit)) : Prop where
  data : ∃ c rd ds, ∃ (vs : List Val) (w : Nat), ss[h]? = some c ∧ e.mmaReads x ss h = some rd ∧
    e.mmaCells x c.tm ss.length h = some ds ∧ vs.length = rd.length ∧
    u = ((rd.zip vs).map fun ((fp,op),v) => ⟨fp,.read .weak (.feed op) v⟩) ++
      if ds.isEmpty then [] else [⟨ds,.write .weak w⟩]

theorem matrix (run : Took e s (.mma k dst o a aT b i ms sc en) r z) :
    ∃ x ss, e.mmaOf s k dst o a aT b i ms sc en = some x ∧ e.sides = some ss ∧
      x.ok ss.length ∧ r.own = [r.unit.map fun _ => .issue (.mma x.d (x.m,x.n))] ∧
      r.unit.length = ss.length ∧
      ∀ ⦃h : Nat⦄ ⦃u⦄, r.unit[h]? = some u → MatrixUnit e x ss h u := by
  obtain ⟨cs,step⟩ := run
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.guard_eq_some',Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨x,hx,ss,hs,_,⟨ok,len⟩,_,_,us,hu,rfl,_⟩ := step
  obtain ⟨size,atIndex⟩ := mapM_getElem? hu
  refine ⟨x,ss,hx,hs,ok,rfl,by simpa [len] using size,?_⟩
  intro h u atH
  obtain ⟨⟨m,vs,ws⟩,ix,eq⟩ := Option.bind_eq_some_iff.mp ((atIndex h).trans atH)
  have key := (List.getElem?_zip_eq_some.mp ix).1
  have same : h = m := by
    obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp key
    simpa using eq
  subst m
  simp only [Option.bind_eq_some_iff,Option.guard_eq_some',Option.some.injEq] at eq
  obtain ⟨rd,atR,c,atC,ds,atD,_,⟨length,_⟩,rfl⟩ := eq
  exact ⟨c,rd,ds,vs,_,atC,atR,atD,length,rfl⟩

theorem MatrixUnit.input (unit : MatrixUnit e x ss h u)
    {fp : List L} {v : Val} {op : AsyncOperand}
    (actual : u[j]? = some ⟨fp,.read .weak (.feed op) v⟩) :
    ∃ rd, e.mmaReads x ss h = some rd ∧ rd[j]? = some (fp,op) := by
  obtain ⟨c,rd,ds,vs,w,_,read,_,len,rfl⟩ := unit.data
  refine ⟨rd,read,?_⟩
  by_cases lt : j < rd.length
  · rw [List.getElem?_append_left (by simpa [len] using lt),List.getElem?_map] at actual
    obtain ⟨⟨⟨_,_⟩,_⟩,ix,eq⟩ := Option.map_eq_some_iff.mp actual
    cases eq
    exact (List.getElem?_zip_eq_some.mp ix).1
  rw [List.getElem?_append_right (by simpa [len] using Nat.le_of_not_lt lt)] at actual
  have last := List.mem_of_getElem? actual
  split at last <;> simp at last

end Lachesis.Project
