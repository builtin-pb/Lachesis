import Kernels.DeepSeekRouter.Producer.Walk
import Proofs.Kit.ApproxTotal

/-! # Approximate instructions keep their exact model relation -/

namespace Lachesis.Router.Producer
open Front Flow Lachesis.Float AllReduce

theorem W.approx {e : Env Reg Location} {good : Record → Prop} {T : Track e good} {g : Gate}
    {i j pc m x : Nat} {b : Regs} {rs : Acts} {fn : Fn} {ftz : Bool}
    {as : List (Src Reg)} {ns : List Nat} (p : W T g i j pc m b rs)
    (_hc : fp32.line pc = (none,.approx fn ftz x as))
    (hs : Site pc fun f => (none,.approx fn ftz (reg f x) (as.map (src f))))
    (hv : vals 0 b as = some ns) (hl : as.length = fn.arity) :
    ∃ v, Holds fn ftz ns v ∧ W T g i (j+1) (pc+1) m ((x,v)::b) rs := by
  have read := p.run.here.kn.opds p.text ((bank_vals g b as).trans hv)
  have can : Can e (T.state j) (.approx fn ftz (reg g x) (as.map (src g))) := by
    let pick : Pick :=
      { num := fun _ => 0, approx := fun f t vs => some ⟨_,(holds_total f t vs).choose_spec⟩ }
    refine ⟨.all,pick,⟨[],[]⟩,((T.state j).set (reg g x) (holds_total fn ftz ns).choose).adv,?_⟩
    simp [Instr.step,read,hl,guard,pick]
  obtain ⟨_,c,step⟩ := T.took (p.run.here.fetch p.text (hs.bound g) (hs.real g)) can
  simp [Instr.step,read,hl,guard,Option.bind_eq_some_iff] at step
  obtain ⟨v,got,eq,hz⟩ := step
  have holds : Holds fn ftz ns v := by
    cases hx : c.approx fn ftz ns with
    | none => rw [hx] at got; cases got
    | some r =>
      rw [hx] at got
      have same : r.val = v := Option.some.inj got
      exact same ▸ r.property
  refine ⟨v,holds,p.text,p.run.path.silent (p.run.live p.text (hs.bound g)) eq.symm,?_⟩
  rw [← hz,hs.next]; exact (p.run.here.set _ _).next

end Lachesis.Router.Producer
