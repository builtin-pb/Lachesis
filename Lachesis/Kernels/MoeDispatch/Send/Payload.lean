import Kernels.MoeDispatch.Send.Source
import Kernels.MoeDispatch.Send.Pointer
import Kernels.MoeDispatch.Send.Loop

/-! # One pass over the destinations

Every active lane uses its plane's table. The two vectors of an
activation lane share the same destination read for each column. -/

namespace Lachesis.Dispatch.Send
open Front Lachesis.Flow

def fanEnd (gate u : Nat) (d : Nat → VectorRead) :=
  if 241 < u then gate+2 else Loop.pos (nextCol u) (gate+5) d 8

variable {S : Launches} {C : Calls} {t : S.Thread} {good : Record → Prop}
    {T : Track (S.prog.env t) good}
    {i n r u z m : Nat} {x : Inputs}

def fan (t : S.Thread) (gate u : Nat) (x : Inputs) (d : Nat → VectorRead) :=
  if 241 < u then [] else
    Loop.log (nextCol u) (forward (S:=S) t u x) (gate+5) d 8

set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

theorem distribute (H : History S C) (hk : t.1.val/8%6 = 1) (hu : u < 256)
    (w : T.Walk (i+1) (i+1) 355 m ((248,ind (241 < u))::loaded n r u z x) []) :
    ∃ d, T.Walk (i+1) (fanEnd i u d) Site.copied m (args n r u) (fan (S:=S) t i u x d) := by
  have h := H.kernel_text t hk
  have w := w.branch (w := ind (241 < u)) h rfl rfl rfl
  by_cases off : 241 < u
  · rw [ite_eq_right (ind_ne.mpr off)] at w
    refine ⟨fun _ => ⟨.all,.all⟩,?_⟩
    rw [fanEnd,fan,ite_eq_left off,ite_eq_left off]
    exact w.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)
  rw [ite_eq_left (ind_zero off)] at w
  let p := plane u
  have hp : p < 4 := plane_lt u
  have w := w.alu (ns := [p,6]) (w := 64*p) h rfl rfl rfl rfl rfl
    (by rw [a_shl (P := 64) rfl]; omega)
  have w := w.alu (ns := [1024]) (w := 1024) h rfl rfl rfl rfl rfl rfl
  have w := w.alu (ns := [1024,64*p]) (w := 1024+64*p) h rfl rfl rfl rfl rfl
    (by rw [a_add,Nat.mod_eq_of_lt (by omega)])
  obtain ⟨d,s⟩ := Loop.run (T:=T) (n:=8) (pc:=fanPC) (m:=m)
    (next:=nextCol u) (events:=forward (S:=S) t u x)
    (regs:=fun _ => vector n r u x) (i:=i+5)
    ⟨.all,.all⟩ (fun _ ha _ q => column H hk hu ha q)
    (w.resume.keep _ (by
      unfold loaded vector Inputs.regs
      rw [ite_eq_right off]
      split <;> repeat' first | refine ⟨rfl,?_⟩ | trivial))
  refine ⟨d,?_⟩
  rw [fanEnd,fan,ite_eq_right off,ite_eq_right off]
  exact (w.join s).keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)

end Lachesis.Dispatch.Send
#print axioms Lachesis.Dispatch.Send.distribute
