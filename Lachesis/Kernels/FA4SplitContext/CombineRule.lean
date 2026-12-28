import Kernels.FA4SplitContext.CombineProtect

/-! # Control rules for the output address slice

A line outside the slice can fail and leave an arbitrary register.
The slice uses operands whose availability was checked by backwards
propagation.
-/

namespace Lachesis.FA4SplitContext.Combine.Control
open Front Flow

variable {L : Type} {e : Env Reg L} {s z : State} {r : StepOut L}
  {target pc W : Nat} {P : State → Prop} {b : Regs}
  {x v j : Nat} {o : AluOp} {as : List (Src Nat)} {ns : List Nat}
  (T : Text e target W)
include T

theorem at_store {i : Instr Reg} (code : combine.line target = (none,i))
    (ok : supported i) (last : targets target 569 i = [target+1,569])
    (finish : ∀ s, Knows s b → P s) : Proves e target P target b := by
  intro s pc known _ rs z issued eq
  cases rs with
  | nil => cases issued; exact finish _ known
  | cons r rs =>
    obtain ⟨y,v,tail⟩ := issued
    have line : e.code[s.pc]? = some (none,i) := by
      rw [pc,← code]
      exact T.code.code (Nat.blt_eq.mpr (by have := T.goal; omega))
    have mem := (edge ok line v).1
    rw [T.size,pc,last] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    have := T.goal
    exact after T (by omega) (by omega) tail eq

theorem alu (range : 19 ≤ pc ∧ pc < target)
    (code : combine.line pc = (none,.alu o x as))
    (src : vals W b as = some ns) (len : as.length = o.arity)
    (sure : o.unspec ns = none) (eval : o.apply ns = v)
    (next : Proves e target P (pc+1) ((x,v)::b)) :
    Proves e target P pc b := by
  intro s eq known init rs z issued final
  cases rs with
  | nil => cases issued; omega
  | cons r rs =>
    obtain ⟨y,step,rest⟩ := issued
    have at_ : At (fun _ => True) s pc s.meets b := ⟨eq,rfl,known,trivial⟩
    have line := at_.fetch T.code (Nat.blt_eq.mpr (by have := T.goal; omega)) code
    have valid := real step ((alu_can T.code at_ src len ((gives_apply sure).2 eval.symm)).valid line rfl)
    obtain ⟨_,w,gives,hy⟩ := alu_did T.code at_ src len (took line rfl valid)
    rw [(gives_apply sure).1 gives,eval] at hy
    refine next hy.pc hy.kn ?_ rest final
    by_cases short : s.pc < 310
    · exact advance T.code T.size (by omega) short init step
    have := hy.pc
    exact has_after (by omega)

theorem branch (range : 19 ≤ pc ∧ pc < target)
    (code : combine.line pc = (some (x,true),.bra j))
    (loc : b.lookup x = some v)
    (to_ : 310 ≤ pc → 310 ≤ j)
    (yes : v ≠ 0 → Proves e target P j b)
    (no : v = 0 → Proves e target P (pc+1) b) :
    Proves e target P pc b := by
  intro s eq known init rs z issued final
  cases rs with
  | nil => cases issued; omega
  | cons r rs =>
    obtain ⟨y,n,rest⟩ := issued
    have at_ : At (fun _ => True) s pc s.meets b := ⟨eq,rfl,known,trivial⟩
    have line := at_.fetch T.code (Nat.blt_eq.mpr (by have := T.goal; omega)) code
    let future := if v = 0 then pc+1 else j
    have steps (u d) : step e s u d (some (x,true)) (.bra j) =
        some (⟨[],[]⟩,{s with pc:=future}) := by
      by_cases pred : v = 0 <;> simp [step,at_.guard loc,eq,future,Instr.step,TState.adv,pred]
    have valid := real n (by
      refine ⟨⟨[],[]⟩,{s with pc:=future},?_⟩
      unfold Valid
      rw [line]
      exact ⟨.all,.all,steps ..⟩)
    unfold Valid at valid
    rw [line] at valid
    obtain ⟨u,d,st⟩ := valid
    rw [steps u d] at st
    cases st
    have defn : Has {s with pc:=future} := by
      by_cases short : s.pc < 310
      · exact advance T.code T.size (by omega) short init n
      apply has_after
      change 310 ≤ future
      unfold future
      split <;> omega
    by_cases pred : v = 0
    · exact no pred (s:={s with pc:=future}) (if_pos pred) known defn rest final
    exact yes pred (s:={s with pc:=future}) (if_neg pred) known defn rest final

theorem split_path (range : 19 ≤ pc ∧ pc < target)
    (code : combine.line pc = (some (x,true),.bra j))
    (to_ : 310 ≤ pc → 310 ≤ j)
    (yes : Proves e target P j b) (no : Proves e target P (pc+1) b) :
    Proves e target P pc b := by
  intro s eq known init rs z issued final
  cases rs with
  | nil => cases issued; omega
  | cons r rs =>
    obtain ⟨y,n,rest⟩ := issued
    have at_ : At (fun _ => True) s pc s.meets b := ⟨eq,rfl,known,trivial⟩
    have line := at_.fetch T.code (Nat.blt_eq.mpr (by have := T.goal; omega)) code
    obtain ⟨jump,keep⟩ := edge (i:=.bra j) rfl line n
    simp only [targets,eq,T.size,List.mem_cons,List.not_mem_nil,or_false] at jump
    have kn : Knows y b := by
      intro d w h
      rw [keep d (by simp [Instr.dsts])]
      exact known h
    have has : Has y := by
      by_cases short : s.pc < 310
      · exact advance T.code T.size (by omega) short init n
      exact has_after (by omega)
    rcases jump with same|go|end_
    · exact no same kn has rest final
    · exact yes go kn has rest final
    exact after T (by have := T.goal; omega) (.inr end_) rest final

theorem bypass (big : target < pc) (legal : pc ≤ 566) : Proves e target P pc b := by
  intro s eq _ _
  exact after T (by omega) (by omega)

end Lachesis.FA4SplitContext.Combine.Control
