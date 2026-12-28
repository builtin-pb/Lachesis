import Kernels.FA4SplitContext.W15ElectionLock

/-! # Computing the common registers

After the final ballot branch, packet arithmetic can vary freely.
No result of those divisions can steer a later rendezvous. -/
namespace Lachesis.FA4SplitContext.W15.Uniform
open Front Flow Combine.Control
open Dispatch (Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t u : S.Thread}
  {H : History c S p f a} {m i i' j j' pc d : Nat} {o o' : Offer}
  {s z s' z' : State} {r r' : Record} {as : List (Src Reg)} {op : AluOp}

theorem applied (line : (S.prog.env t).code[s.pc]? = some (none,.alu op d as))
    (step : Next (S.prog.env t) s r z) {vs : List Nat}
    (args : as.mapM (s.val (S.prog.env t)) = some vs)
    (arity : as.length=op.arity)
    (quiet : op.unspec vs = none) : z.regs d = some (op.apply vs) := by
  have eq : op.gives vs (op.apply vs) := (gives_apply quiet).2 rfl
  have can : Can (S.prog.env t) s (.alu op d as) := by
    exact ⟨.all,.all (op.apply vs),⟨[],[]⟩,(s.set d (op.apply vs)).adv,
      by simp [Instr.step,args,arity,guard,eq]⟩
  obtain ⟨_,c,h⟩ := took line rfl (real step (can.valid line rfl))
  simp only [Instr.step,args,arity,Option.bind_eq_bind,Option.bind_some,true_and,
    Option.bind_eq_some_iff,Option.guard_eq_some',Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
  obtain ⟨_,hg,_,rfl⟩ := h
  simp [TState.adv,TState.set,(gives_apply quiet).1 hg]

theorem integral.quiet {vs} (h : integral op) : op.unspec vs = none := by
  cases op <;> first | contradiction | rfl

structure Steps (H : History c S p f a) (t u : S.Thread)
    (m i i' : Nat) (o o' : Offer) (j j' : Nat)
    (s s' : State) (r r' : Record) (z z' : State) : Prop
    extends Paired H t u m i i' o o' j j' s s' where
  hr : (H.runs t)[j]? = some r
  hr' : (H.runs u)[j']? = some r'
  step : Next (S.prog.env t) s r z
  step' : Next (S.prog.env u) s' r' z'
  rest : Journey H t m i o (j+1) z
  rest' : Journey H u m i' o' (j'+1) z'

namespace Steps
variable (P : Steps H t u m i i' o o' j j' s s' r r' z z')
include P

theorem lines {l} (h : Tile.lineAt s.pc = l) :
    (S.prog.env t).code[s.pc]? = some l ∧ (S.prog.env u).code[s'.pc]? = some l := by
  have a := (Tile.decoded_step H P.left.ht P.step).2.1
  have b := (Tile.decoded_step H P.right.ht P.step').2.1
  rw [h] at a
  rw [←P.pc,h,P.pc] at b
  exact ⟨a,b⟩

theorem operands_equal (args : as.all (known (bank s.pc))) :
    ∃ vs, as.mapM (s.val (S.prog.env t)) = some vs ∧
      as.mapM (s'.val (S.prog.env u)) = some vs := by
  induction as with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons a as ih =>
    rw [List.all_cons] at args
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp args
    obtain ⟨x,left,right⟩ := P.get head
    obtain ⟨vs,ls,rs⟩ := ih tail
    exact ⟨x::vs,by simp [List.mapM_cons,left,ls],by simp [List.mapM_cons,right,rs]⟩

theorem alu
    (line : Tile.lineAt s.pc = (none,.alu op d as))
    (arity : as.length = op.arity) (args : as.all (known (bank s.pc)))
    (kind : integral op) : same z z' d := by
  obtain ⟨l,l'⟩ := P.lines line
  obtain ⟨vs,left,right⟩ := P.operands_equal args
  exact ⟨_,applied l P.step left arity (integral.quiet kind),
    applied l' P.step' right arity (integral.quiet kind)⟩

theorem select (pc : s.pc = 537) (line : Tile.lineAt s.pc = (none,.alu op d as)) :
    same z z' d := by
  rw [pc] at line
  have eq : d = 369 := by
    change (none,Instr.alu .selp 369 [.reg 465,.reg 311,.reg 423]) = _ at line
    cases line
    rfl
  subst d
  obtain ⟨v,h,g⟩ := P.bankEq 465 (by rw [pc]; decide +kernel)
  exact ⟨v,Enter.reuse P.left.toJourney pc P.left.warp h P.step P.rest,
    Enter.reuse P.right.toJourney (P.pc.symm.trans pc) P.right.warp g P.step' P.rest'⟩

end Steps
end Lachesis.FA4SplitContext.W15.Uniform
#print axioms Lachesis.FA4SplitContext.W15.Uniform.Steps.alu
