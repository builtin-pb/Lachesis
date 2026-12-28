import Kernels.FA4Backward.Main.GuardLocation

/-! # Read-only argument bytes -/

namespace Lachesis.Backward.Main.Guard
open Front Setup Exec Script
open FA4Causal (sm sm_eq)

set_option maxRecDepth 12000
set_option maxHeartbeats 1100000

variable {S : Launches} {D : Setup S} {t u : S.Thread} {H : History S}
  {pos : S.Thread → Nat → Nat} {e y o v w a q z : H.E} {i j k n m c d p r : Nat}
  {x : Ev Place} {l : Place}

variable {r' : Record} {st : List (Lachesis.Access Place Nat .unit)}
  {b : Lachesis.Access Place Nat .unit} {z' : Loc}
local notation "I" => ids S.Thread (Nat × Nat) (Nat × Nat) Place S.host


theorem param_only (D : Setup S) (ok : H.Sound) (tag : l.1 = some 1)
    (sp : H.X.space l = .param) (ni : ¬H.X.IsInit e) (hi : H.X.In e l) : H.X.Data e := by
  rcases private_use D ok ni hi tag with ⟨t,h,use⟩|arg
  · obtain ⟨o,z⟩ := l
    change o = some 1 at tag
    subst o
    rw [H.graph.space] at sp
    have one : 1 < S.launches.length := by simp [D.ls]
    change ((some 1).bind (S.launches[·]?)).elim Space.global (·.d.V.spaceOf z) = .param at sp
    rw [Option.bind_some,List.getElem?_eq_getElem one] at sp
    cases z <;> try cases sp
    case byte v p o =>
      cases p with
      | none => exact False.elim use
      | some p => obtain ⟨c,_|_⟩ := p <;> cases sp
  exact arg.2.2

theorem param {done : Prop} (D : Setup S) (ok : H.Sound) (tag : l.1 = some 1)
    (sp : H.X.space l = .param) (ready : S.prog.init l ≠ .leftover) :
    H.X.Protected l done := by
  refine ⟨fun _ wr _ ni _ hi _ _ => (ni (H.parameter_writer D sp wr hi)).elim,
    History.param_fed D sp ready,?_,fun _ _ _ wr ni _ hi => ni (H.parameter_writer D sp wr.1 hi),
    fun _ _ _ _ _ _ => by rw [sp]; decide,?_,
    fun _ _ _ wr ni hi => (ni (H.parameter_writer D sp wr hi)).elim⟩
  · intro fed e ni _ hi op ho
    have data := param_only D ok tag sp ni hi
    exact data.2.2 _ ho (fun rd => fed.value H.ok rd data.1)
  intro _ _ remote
  have bad := remote.2.2.1
  simp [sp] at bad

end Lachesis.Backward.Main.Guard
#print axioms Lachesis.Backward.Main.Guard.param
