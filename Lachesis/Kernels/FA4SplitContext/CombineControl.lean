import Kernels.FA4SplitContext.CScanEntry
import Proofs.Kit.Sym
import Proofs.Kit.Warp.LaneStep

/-! # Control flow with arbitrary memory replies

To justify the cumulative-query reads one first needs to know that a
malformed earlier reply cannot direct a store into the prefix array.
Work with Next throughout, including the suffix after a stuck step.
-/

namespace Lachesis.FA4SplitContext.Combine.Control
open Front Flow
variable {L : Type} {e : Env Reg L} {s z : State} {r : StepOut L} {g : Guard Reg}
  {i : Instr Reg} {u : Told} {p : Pick}

def targets (pc last : Nat) : Instr Reg → List Nat
  | .bra dst => [pc+1,dst,last]
  | _ => [pc+1,last]

def supported : Instr Reg → Bool
  | .bra .. | .exit => true
  | i => (Sym.writes i).isSome

theorem edge (ok : supported i)
    (code : e.code[s.pc]? = some (g,i)) (h : Next e s r z) :
    z.pc ∈ targets s.pc e.code.length i ∧ ∀ d ∉ i.dsts, z.regs d = s.regs d := by
  classical
  have val {s z : State} {r} (code : e.code[s.pc]? = some (g,i))
      (h : Valid e s r z) :
      z.pc ∈ targets s.pc e.code.length i ∧ ∀ d ∉ i.dsts, z.regs d = s.regs d := by
    obtain ⟨_,_,hc,f⟩ := Warp.stepFacts h
    cases Option.some.inj (hc.symm.trans code)
    refine ⟨?_,f.regs⟩
    unfold Valid at h
    rw [code] at h
    rcases post_of_step h with ⟨_,_,_,yes⟩|⟨_,rfl,rfl⟩
    · by_cases hw : (Sym.writes i).isSome
      · obtain ⟨ds,hd⟩ := Option.isSome_iff_exists.mp hw
        obtain rfl := Sym.writes_dsts hd
        rcases Sym.step_frame hd yes with ⟨next,_⟩ | ⟨_,end_,_⟩
        · rw [next]; cases i <;> exact .head _
        · rw [end_]; unfold targets; split <;> simp
      unfold supported at ok
      split at ok
      · cases yes; simp [targets]
      · cases yes; simp [targets]
      · exact (hw ok).elim
    · cases i <;> exact .head _
  rcases h with h|h
  · exact val code h
  cases h with
  | error pick line _ =>
    cases Option.some.inj (line.symm.trans code)
    constructor
    · simp only [TState.past]
      split <;> unfold targets <;> split <;> simp
    intro d hd
    simp only [TState.past,hd,↓reduceIte]
  | @unset _ _ _ _ full _ line _ _ v rest =>
    cases Option.some.inj (line.symm.trans code)
    exact ⟨(val (s:={s with regs:=full}) code v).1,rest⟩

def operands : Instr Reg → Option (List (Src Reg))
  | .alu _ _ xs => some xs
  | .ld _ _ _ [_] a => some [a]
  | .vote _ _ a _ m => some [a,m]
  | .shfl _ _ _ a b c m => some [a,b,c,m]
  | _ => none

private theorem filled {x : Nat} {a : Src Reg} {full : Reg → Option Nat}
    (fill : ∀ d v, s.regs d = some v → full d = some v)
    (h : s.val e a = some x) : ({s with regs := full} : State).val e a = some x := by
  cases a with
  | reg d => exact fill d x h
  | imm | shared => exact h
  | disp d w k =>
    cases hv : s.regs d with
    | none => simp [TState.val,hv] at h
    | some v => simpa [TState.val,fill d v hv] using (show some (ofInt w (v+k)) = some x from by
        simpa [TState.val,hv] using h)

private theorem read_same {xs : List (Src Reg)} {s t : State}
    (eq : ∀ a ∈ xs, t.val e a = s.val e a) : xs.mapM (t.val e) = xs.mapM (s.val e) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons,List.mapM_cons,eq x (.head _),ih (fun a h => eq a (.tail _ h))]

private theorem taken {xs : List (Src Reg)} (ops : operands i = some xs)
    (init : ∀ a ∈ xs, ∃ v, s.val e a = some v)
    (code : e.code[s.pc]? = some (none,i))
    (stuck : ∀ r z, ¬Valid e s r z)
    {full : Reg → Option Nat} (fill : ∀ d v, s.regs d = some v → full d = some v)
    (does : Valid e {s with regs:=full} r z) : False := by
  let t := {s with regs:=full}
  have eq (a) (ha : a ∈ xs) : t.val e a = s.val e a := by
    obtain ⟨v,hv⟩ := init a ha
    exact (filled fill hv).trans hv.symm
  change Valid e t r z at does
  unfold Valid at does
  rw [show e.code[t.pc]? = some (none,i) from code] at does
  obtain ⟨y,p,h⟩ := does
  apply show (∃ r z, Valid e s r z) → False from fun ⟨r,z,v⟩ => stuck _ _ v
  suffices ∃ r z, Instr.step e s y p i = some (r,z) by
    obtain ⟨r,z,h⟩ := this
    refine ⟨r,z,?_⟩
    unfold Valid
    rw [code]
    exact ⟨y,p,h⟩
  change Instr.step e t y p i = some (r,z) at h
  unfold operands at ops
  split at ops <;> cases ops
  · have heq := read_same eq
    simp only [Instr.step,heq,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at h ⊢
    obtain ⟨_,a,_,b,_⟩ := h
    exact ⟨_,_,_,a,_,b,rfl⟩
  · rename_i sem sp k d a
    simp only [Instr.step,loadStep,eq a (by simp),Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at h ⊢
    obtain ⟨_,a,_,b,_⟩ := h
    exact ⟨_,_,_,a,_,b,rfl⟩
  · rename_i mode d a neg m
    simp only [Instr.step,meetStep,Instr.mask,eq a (by simp),eq m (by simp),Option.bind_eq_bind,
      Option.bind_some,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h ⊢
    obtain ⟨_,a,_,b,_,c,_⟩ := h
    exact ⟨_,_,_,a,_,b,_,c,rfl⟩
  · rename_i mode d q a b c m
    simp only [Instr.step,meetStep,Instr.mask,eq a (by simp),eq b (by simp),eq c (by simp),
      eq m (by simp),Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at h ⊢
    obtain ⟨_,a,_,b,_,c,_,d,_,f,_⟩ := h
    exact ⟨_,_,_,a,_,b,_,c,_,d,_,f,rfl⟩

private theorem meet_def {x : Nat} {so : Option State}
    (h : meetStep e s i x false u p [] so = some (r,z))
    (set : ∀ t ∈ so, ∀ d ∈ i.dsts, ∃ v, t.regs d = some v) :
    ∀ d ∈ i.dsts, ∃ v, z.regs d = some v := by
  simp only [meetStep,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨_,_,_,_,_,_,h⟩ := h
  intro d hd
  split at h
  · cases so with
    | none => cases h; simp [TState.past,hd]
    | some t => cases h; exact set t rfl d hd
  · cases h; simp [TState.past,hd]

theorem assigned {xs : List (Src Reg)} (ops : operands i = some xs)
    (init : ∀ a ∈ xs, ∃ v, s.val e a = some v)
    (code : e.code[s.pc]? = some (none,i)) (h : Next e s r z) :
    ∀ d ∈ i.dsts, ∃ v, z.regs d = some v := by
  rcases h with h | h
  · unfold Valid at h
    rw [code] at h
    obtain ⟨u,p,h⟩ := h
    change Instr.step e s u p i = some (r,z) at h
    unfold operands at ops
    split at ops
    · simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
        Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨_,_,_,_,rfl,rfl⟩ := h
      simp [Instr.dsts,TState.adv,TState.set]
    · simp only [Instr.step,loadStep,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
        Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨_,_,_,_,rfl,rfl⟩ := h
      simp [Instr.dsts,TState.adv,TState.set]
    · simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
      obtain ⟨_,_,h⟩ := h
      exact meet_def h (by simp [Instr.dsts,TState.set])
    · simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
      obtain ⟨_,_,_,_,_,_,h⟩ := h
      apply meet_def h
      intro t ht
      obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp ht
      intro d hd
      rcases List.mem_cons.mp hd with rfl|h
      · simp [TState.set]; split <;> simp
      cases List.mem_singleton.mp h
      simp [TState.set]
    contradiction
  cases h with
  | error _ line _ =>
    cases Option.some.inj (line.symm.trans code)
    exact fun d hd => by simp [TState.past,hd]
  | unset line stuck fill v _ =>
    exact (taken ops init code stuck fill v).elim

end Lachesis.FA4SplitContext.Combine.Control
