import Kernels.FA4SplitContext.W15ElectionWrite

/-! # Agreement on branches outside the intervals of independent work

At PC 540 only one successor admits a later meeting. The two
successors at PC 741 both lead out of the scheduler. None of the shared loads' return values is needed. -/
namespace Lachesis.FA4SplitContext.W15.Uniform
open Front Flow Combine.Control
open Dispatch (Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t u : S.Thread}
  {H : History c S p f a} {m i i' j j' pc d x k b v : Nat} {o o' : Offer}
  {s z s' z' : State} {r r' : Record}

private theorem taken (code : (S.prog.env t).code[s.pc]? = some (some (x,true),.bra d))
    (h : Next (S.prog.env t) s r z) (bit : s.regs x = some v) :
    z.pc = if v=0 then s.pc+1 else d := by
  let future := if v=0 then s.pc+1 else d
  have steps (u a) : step (S.prog.env t) s u a (some (x,true)) (.bra d) =
      some (⟨[],[]⟩,{s with pc:=future}) := by
    by_cases pred : v=0 <;> simp [step,Guard.eval,TState.val,bit,future,Instr.step,TState.adv,pred]
  have valid := real h (by
    refine ⟨⟨[],[]⟩,{s with pc:=future},?_⟩
    unfold Valid
    rw [code]
    exact ⟨.all,.all,steps ..⟩)
  unfold Valid at valid
  rw [code] at valid
  obtain ⟨u,a,st⟩ := valid
  rw [steps u a] at st
  cases st
  rfl

theorem Lane.moving (P : Lane H t m i o j s) (direct : joinAt s.pc = s.pc) :
    (!(Tile.lineAt s.pc).2.mask.isSome || issuing s.pc (Tile.lineAt s.pc)) = true ∧
      stable s.pc (Tile.lineAt s.pc) ∧
      ∀ q ∈ targets s.pc 5311 (Tile.lineAt s.pc).2, progress s.pc q (Tile.lineAt s.pc) := by
  have ok := (Bool.and_eq_true_iff.mp P.valid).2
  rw [if_pos (Nat.beq_eq.mpr direct)] at ok
  simp only [Bool.and_eq_true,List.all_eq_true] at ok
  exact ⟨ok.1.1,ok.1.2,ok.2⟩

private theorem regular {g op} (h : stable pc (g,op)) :
    targets pc 5311 op = [pc+1,5311] ∨
      ∃ x y, g=some (x,true) ∧ op=.bra y ∧ (x ∈ bank pc ∨ pc=540 ∨ pc=741) := by
  cases op <;> try exact .inl rfl
  right
  cases g with
  | none => contradiction
  | some g =>
    obtain ⟨x,_|_⟩ := g
    · contradiction
    exact ⟨_,_,rfl,rfl,by simpa [stable,or_assoc] using h⟩

theorem Steps.direction (P : Steps H t u m i i' o o' j j' s s' r r' z z')
    (direct : joinAt s.pc = s.pc) : z.pc=z'.pc := by
  have ok := (P.left.moving direct).2.1
  have l := (Tile.decoded_step H P.left.ht P.step).2.2.1
  have h := (Tile.decoded_step H P.right.ht P.step').2.2.1
  rw [←P.pc] at h
  obtain ⟨a,b⟩ := P.left.sealed P.step P.rest
  obtain ⟨a',b'⟩ := P.right.sealed P.step' P.rest'
  cases line : Tile.lineAt s.pc with
  | mk g op =>
    rw [line] at ok
    rcases regular ok with same|⟨x,y,rfl,rfl,v⟩
    · rw [line] at l h
      change z.pc ∈ targets s.pc 5311 op at l
      change z'.pc ∈ targets s.pc 5311 op at h
      simp [same,b,b'] at l h
      exact l.trans h.symm
    rcases v with v|pc|pc
    · obtain ⟨_,r,r'⟩ := P.bankEq x v
      obtain ⟨left,right⟩ := P.lines line
      rw [taken left P.step r,taken right P.step' r',P.pc]
    · rw [pc] at l h
      change z.pc ∈ [541,742,5311] at l
      change z'.pc ∈ [541,742,5311] at h
      simp [a,b,a',b'] at l h
      exact l.trans h.symm
    · rw [pc] at l h
      change z.pc ∈ [742,742,5311] at l
      change z'.pc ∈ [742,742,5311] at h
      simp [a,b] at l

end Lachesis.FA4SplitContext.W15.Uniform
#print axioms Lachesis.FA4SplitContext.W15.Uniform.Steps.direction
