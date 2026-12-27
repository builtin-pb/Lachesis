import Kernels.AllReduce.Actions

/-! # Scalar loads whose answers are constrained by the prefix

The input is a choice the thread can make past the cut and a condition
on every preferred choice. The condition can determine a number exactly
or just identify the range of a pointer. -/

namespace Lachesis
open Front Flow
open AllReduce (Track Record Location)

namespace Dispatch

def oneRead (ls : List Location) (x : Val) : Record :=
  ⟨[[.acc ⟨ls,.read .weak .ret x⟩]],[]⟩

def Known (good : Record → Prop) (ls : List Location) (v : Nat) : Prop :=
  ∀ x, good (oneRead ls x) ↔ x = .num v

end Dispatch

namespace AllReduce.Track.Walk
open Dispatch (oneRead Known)
variable {e : Env Reg Location} {good : Record → Prop} {T : Track e good}
    {line : Nat → Flow.Line} {N i j pc m : Nat} {b : Regs} {rs : List (Nat × Record)}
    {sp : Win} {ls : List Location} {a : Src Reg} {v x z k : Nat} (p : T.Walk i j pc m b rs)
include p

theorem readAllowed {P : Nat → Prop}
    (h : OfText e line N 0) (hp : Nat.blt pc N = true)
    (hc : line pc = (none,.ld .weak sp k [x] a)) (ha : opd 0 b a = some v)
    (mem : e.elems sp k 1 v = some [ls]) (ex : ∃ z : Nat, good (oneRead ls (.num z)))
    (sound : ∀ y, good (oneRead ls y) → ∃ z, y = .num z ∧ z < 2^(8*k) ∧ P z) :
    ∃ z, P z ∧ T.Walk i (j+1) (pc+1) m ((x,z)::b) (rs ++ [(j,oneRead ls (.num z))]) := by
  let op : Instr Reg := .ld .weak sp k [x] a
  have step (u : Told) (c : Pick) : Instr.step e (T.state j) u c op =
      some (oneRead ls (u.own 0), ((T.state j).set x ((u.own 0).loaded k (c.num 0))).adv) := by
    simp only [op,Instr.step,loadStep,p.here.kn.opd h ha,Option.bind_eq_bind,Option.bind_some,
      List.length_cons,List.length_nil,mem]
    rfl
  have line := p.here.fetch h hp hc
  obtain ⟨w,hw⟩ := ex
  let u₀ := {Told.all with own := fun _ => Val.num w}
  have chosen : good (T.recd j) :=
    T.prefer j ⟨_,_,valid_of (told:=u₀) (pick:=.all) line (step _ _),hw⟩
  obtain ⟨u,c,hstep⟩ := T.took line ⟨u₀,.all,_,_,step _ _⟩
  obtain ⟨hr,hz⟩ := Prod.mk.inj (Option.some.inj (hstep.symm.trans (step u c)))
  rw [hr] at chosen
  obtain ⟨z,eq,lt,hz'⟩ := sound _ chosen
  rw [eq] at hr hz
  rw [Val.loaded,Nat.mod_eq_of_lt lt] at hz
  exact ⟨z,hz',p.path.act (p.live h hp) hr,by rw [hz]; exact (p.here.set _ _).next⟩

theorem readKnown (h : OfText e line N 0) (hp : Nat.blt pc N = true)
    (hc : line pc = (none,.ld .weak sp k [x] a)) (ha : opd 0 b a = some v)
    (mem : e.elems sp k 1 v = some [ls]) (known : Known good ls z) (bound : z < 2^(8*k)) :
    T.Walk i (j+1) (pc+1) m ((x,z)::b) (rs ++ [(j,oneRead ls (.num z))]) := by
  obtain ⟨_,rfl,w⟩ := p.readAllowed (P := fun y => y = z) h hp hc ha mem
    ⟨z,(known _).mpr rfl⟩ (fun y hy => ⟨z,(known y).mp hy,bound,rfl⟩)
  exact w

end AllReduce.Track.Walk
end Lachesis
#print axioms Lachesis.AllReduce.Track.Walk.readKnown
