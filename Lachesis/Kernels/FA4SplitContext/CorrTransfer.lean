import Kernels.FA4SplitContext.CorrStepDrop
import Kernels.FA4SplitContext.CorrActive

/-! # The two neighboring Tensor Memory instructions of a rescaled slice -/
namespace Lachesis.FA4SplitContext
open Front Flow Prepare Tile
open Dispatch (Location Record)

theorem Prepare.Along.record {L : Type} {k j : Nat} {es : List (Entry L)}
    {rs : List (StepOut L)} {x : Entry L} {r : StepOut L}
    (Q : Along k es rs) (active : ∀ y ∈ es, y.Active) (atX : es[j]? = some x)
    (hr : rs[Q.pos j]? = some r) : recordAt rs j = r := by
  obtain ⟨r',hr',shape,_⟩ := Q.visit atX
  cases Option.some.inj (hr.symm.trans hr')
  refine recordAt_eq hr (active _ (List.mem_of_getElem? atX) shape) Q.strict ?_ ?_
  · intro u hu
    have key := List.getElem?_eq_getElem (hu.trans (List.getElem?_eq_some_iff.mp atX).1)
    obtain ⟨y,hy,ok,_⟩ := Q.visit key
    exact ⟨Q.strict hu,y,hy,active _ (List.mem_of_getElem? key) ok⟩
  intro i hi z hz ne
  obtain ⟨u,_,_,eq⟩ := Q.cover hz ne
  exact ⟨u,Q.strict.lt_iff_lt.mp (eq.trans_lt hi),eq⟩

namespace Corr.Fix.Block
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  (H : History c S p f a) (B : Block c) (t : S.Thread) {j u g d : Nat}

noncomputable def sliceAt (j u g : Nat) := cursor H B (2*j+u) t+4+2*g

noncomputable def written (j u e : Nat) :=
  writeCell (recordAt (H.runs t) (sliceAt H B t j u (e/16)+1)) (e%16)

set_option maxRecDepth 4096 in
theorem slice_get (hj : j < turns c B.b B.s) (hu : u<2) (hg : g<8)
    (run : (factors H B t (turns c B.b B.s-(j+1)) u).mask u ≠ 0) :
    let F := factors H B t (turns c B.b B.s-(j+1)) u
    let z := tensorAddr t.2.2.val (column u g)
    let cells := rowCells t.2.1.val t.2.2.val (column u g) 16
    let i := sliceAt H B t j u g
    (itinerary H B t)[i]? =
      some (tcRead (S.prog.env t) (issuePC u g) z cells (F.previous g)) ∧
    (itinerary H B t)[i+1]? =
      some (rescaled (S.prog.env t) (3581+232*u+26*(g+1)) z cells (F.previous g)
        (F.factor (S.prog.env t).lane)) := by
  dsimp only [sliceAt]
  obtain ⟨tail,drop⟩ := phase_drop H B t hj hu
  rw [show turns c B.b B.s-1-j=turns c B.b B.s-(j+1) by omega,one,stage,if_neg run] at drop
  rw [Nat.add_assoc, Nat.add_assoc (cursor H B (2*j+u) t)]
  constructor <;> rw [← List.getElem?_drop,drop] <;> interval_cases g <;> rfl

end Corr.Fix.Block
end Lachesis.FA4SplitContext
#print axioms Lachesis.FA4SplitContext.Corr.Fix.Block.slice_get
