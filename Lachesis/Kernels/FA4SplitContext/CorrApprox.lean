import Kernels.FA4SplitContext.PreparePlan
import Proofs.Kit.ApproxTotal

/-! # A unary FTZ approximation with all the choices of the PTX machine -/
namespace Lachesis.FA4SplitContext.Prepare
open Front Flow

variable {L : Type} {e : Env Reg L} {n m W pc : Nat} {tail : List (Entry L)}
  {b : Regs} {line : Nat → Flow.Line} {N : Nat}
  (code : OfText e line N W)
include code

theorem approx {fn : Float.Fn} {v dst : Nat} {src : Src Reg}
    (hp : Nat.blt pc N = true)
    (hc : line pc = (none,.approx fn true dst [src]))
    (arity : fn.arity = 1) (op : vals W b [src] = some [v])
    (next : ∀ w, Float.Holds fn true [v] w → Walk e n (pc+1) m ((dst,w)::b) tail) :
    Walk e (n+1) pc m b tail := by
  refine Go.silent (pc':=pc+1) code hp hc (fun _ _ => rfl) ?_ ?_
  · intro s hs
    refine ⟨.all, {num := fun _ => 0, approx := fun g ftz xs => some ⟨_, (Float.holds_total g ftz xs).choose_spec⟩},
      ⟨[],[]⟩, (s.set dst (Float.holds_total fn true [v]).choose).adv, ?_⟩
    simp [Instr.step,arity,hs.kn.opds code op,guard] <;> rfl
  rintro s r z hs ⟨_,picked,step⟩
  cases hw : picked.approx fn true [v] with
  | none => simp [Instr.step,arity,hs.kn.opds code op,guard,hw] at step
  | some w =>
    simp [Instr.step,arity,hs.kn.opds code op,guard,hw] at step
    obtain ⟨rfl,rfl⟩ := step
    exact ⟨rfl,_,(hs.set dst w.val).next,next w.val w.property⟩

end Lachesis.FA4SplitContext.Prepare

#print axioms Lachesis.FA4SplitContext.Prepare.approx
