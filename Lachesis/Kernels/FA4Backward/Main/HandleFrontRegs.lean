import Kernels.FA4Backward.Main.Issuer

/-! # The issuer's shared addresses

This is independent of the returned handle. The addresses are set
outside predicate guards, and every possible prologue branch stays
on its own side of each definition. Only the role dispatch at the
end needs the warp number. -/

namespace Lachesis.Backward.Main.Handle

open Front Setup Script Warp Lachesis.Flow
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {S : Launches} {D : Setup S} {t : S.Thread}
  {p d off i j : Nat} {g : Guard Reg} {op : Instr Reg} {r : Record} {s z : State}

/-- PC, destination, displacement from the broadcast base. -/
def setters : List (Nat × Nat × Nat) :=
  [(75,77,296),(76,78,64),(78,80,80),(80,82,112),(82,84,144),
   (85,87,104),(91,93,8),(93,95,312),(96,98,24)]

def sharedRegs (t : S.Thread) : Regs :=
  (32,base t) :: setters.map fun b => (b.2.1,base t+b.2.2)

structure Addresses (t : S.Thread) (s : State) : Prop where
  window : s.regs 32 = some (base t)
  role : s.regs 38 = some 12
  set : ∀ p d off, (p,d,off) ∈ setters → p < s.pc → s.regs d = some (base t+off)

theorem Addresses.start (h : s.pc = 30) (b : s.regs 32 = some (base t))
    (w : s.regs 38 = some 12) : Addresses t s := by
  refine ⟨b,w,?_⟩
  intro p d off mem lt
  simp [setters] at mem
  omega

theorem Addresses.knows (a : Addresses t s) (ge : 97 ≤ s.pc) : Knows s (sharedRegs t) := by
  intro r v hv
  have mem := Lachesis.Realizable.Layout.lookup_mem hv
  rw [sharedRegs,List.mem_cons,List.mem_map] at mem
  rcases mem with h|⟨⟨p,d,off⟩,hs,h⟩
  · cases h; exact a.window
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  apply a.set p _ _ hs
  simp [setters] at hs
  omega

theorem factsAt (h : Active D t) (eq : s.pc = p) (hp : Nat.blt p 3164 = true)
    (line : backward.line p = (g,op)) (step : Valid (S.prog.env t) s r z) :
    StepFacts (S.prog.env t) s g op r z := by
  obtain ⟨_,_,code,facts⟩ := stepFacts step
  rw [eq,h.text.code hp,line] at code
  cases code
  exact facts

private theorem write (h : Active D t) {u w : Nat} {o : AluOp}
    (hp : Nat.blt s.pc 3164 = true)
    (line : backward.line s.pc = (none,.alu o d [.reg i,.imm j]))
    (input : s.regs i = some u) (arity : 2 = o.arity)
    (sure : o.unspec [u,j] = none) (value : o.apply [u,j] = w)
    (step : Valid (S.prog.env t) s r z) : z.regs d = some w := by
  have knows : Knows s [(i,u)] := by
    intro a b ha
    have mem := Lachesis.Realizable.Layout.lookup_mem ha
    cases List.mem_singleton.mp mem
    exact input
  have hs : At (fun _ => True) s s.pc s.meets [(i,u)] := ⟨rfl,rfl,knows,trivial⟩
  have code := (h.text.code hp).trans (congrArg some line)
  obtain ⟨_,n,value',after⟩ := alu_did h.text hs (o:=o) (x:=d)
    (as:=[.reg i,.imm j]) (ns:=[u,j])
    (by simp [vals,opd]) arity (took code rfl step)
  have eq := ((gives_apply sure).mp value').trans value
  subst n
  exact after.kn (by simp)

private theorem write_base (h : Active D t) (address : Addresses t s)
    (binding : (p,d,off) ∈ setters) (pc : s.pc = p)
    (step : Valid (S.prog.env t) s r z) : z.regs d = some (base t+off) := by
  have lit : p < 3164 ∧ off < 231424 ∧
      backward.line p = (none,.alu (.add 32) d [.reg 32,.imm off]) := by
    simp [setters] at binding
    rcases binding with b|b|b|b|b|b|b|b|b <;>
      obtain ⟨rfl,rfl,rfl⟩ := b <;> exact ⟨by decide,by decide,rfl⟩
  exact write h (Nat.blt_eq.mpr (pc.trans_lt lit.1)) (pc.symm ▸ lit.2.2)
    address.window rfl rfl (h.offset lit.2.1) step

/-- Successor when the guard holds. -/
private def jump (pc : Nat) : Instr Reg → Option Nat
  | .bra target => some target
  | .brx .. | .exit | .trap => none
  | _ => some (pc+1)

private def safe (pc : Nat) (i : Instr Reg) (dst : Nat) : Bool :=
  32 ∉ i.dsts && 38 ∉ i.dsts && dst ≤ 134 &&
  setters.all fun x =>
    (x.1 = pc || x.2.1 ∉ i.dsts) && (x.1 ≤ pc || dst ≤ x.1)

private noncomputable def check (pc : Nat) : Bool :=
  let i := (backward.line pc).2
  match jump pc i with
  | none => false
  | some dst => pc < dst && safe pc i dst

private theorem checked (hp : 30 ≤ p) (lt : p < 134) : check p := by
  have ok : (List.range' 30 104).all check = true := by decide +kernel
  exact List.all_eq_true.mp ok _ (List.mem_range'_1.mpr (by omega))

private theorem follow_jump {e : Env Reg Place} (step : StepFacts e s g op r z)
    (good : r.fails = false) {target : Nat} (eq : jump s.pc op = some target) :
    z.pc = s.pc+1 ∨ z.pc = target := by
  have pc := step.pc good
  unfold nextPc at pc
  split at pc
  · simp only [jump,Option.some.injEq] at eq
    cases eq
    exact .inr (Option.some.inj pc).symm
  · cases eq
  · cases eq
  · cases pc
  · exact .inl (Option.some.inj pc).symm
  · cases pc

private theorem advance (h : Active D t)
    (lo : 30 ≤ s.pc) (lt : s.pc < 134) (a : Addresses t s)
    (step : Valid (S.prog.env t) s r z) (pass : r.fails = false) :
    s.pc < z.pc ∧ z.pc ≤ 134 ∧ Addresses t z := by
  have code := factsAt h (p:=s.pc) rfl (Nat.blt_eq.mpr (by omega))
    (g:=(backward.line s.pc).1) (op:=(backward.line s.pc).2) rfl step
  have test := checked lo lt
  unfold check at test
  dsimp only at test
  split at test
  · cases test
  next dst he =>
    simp only [safe,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
      List.all_eq_true] at test
    obtain ⟨grow,⟨⟨hx,hw⟩,limit⟩,all⟩ := test
    have jump' := follow_jump code pass he
    refine ⟨by omega,by omega,(code.regs 32 hx).trans a.window,
      (code.regs 38 hw).trans a.role,?_⟩
    intro b d off hit prev
    have ok := all (b,d,off) hit
    dsimp only at ok
    by_cases eq : s.pc = b
    · exact write_base h a hit eq step
    have ne := ok.1.resolve_left (Ne.symm eq)
    rw [code.regs d ne]
    apply a.set b _ _ hit
    have := ok.2
    omega

private def free (op : Instr Reg) : Bool :=
  32 ∉ op.dsts && 38 ∉ op.dsts && setters.all fun b => b.2.1 ∉ op.dsts

private theorem fixed (facts : StepFacts (S.prog.env t) s g op r z)
    (clean : free op = true) (hi : 97 ≤ s.pc) (a : Addresses t s) : Addresses t z := by
  simp only [free,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at clean
  refine ⟨(facts.regs 32 clean.1.1).trans a.window,(facts.regs 38 clean.1.2).trans a.role,?_⟩
  intro p d off hit _
  rw [facts.regs d (clean.2 _ hit)]
  apply a.set p d off hit
  simp [setters] at hit
  omega

/-- Increasing along either branch of every early election. Warp 12
constrains four guards from the branch tree onward. -/
def Route (s : State) :=
  (30 ≤ s.pc ∧ s.pc ≤ 134) ∨
  s.pc = 135 ∧ s.regs 104 = some 0 ∨
  s.pc = 136 ∨ s.pc = 137 ∧ s.regs 105 = some 1 ∨
  s.pc = 192 ∨ s.pc = 193 ∧ s.regs 142 = some 1 ∨
  s.pc = 757 ∨ s.pc = 758 ∧ s.regs 651 = some 0 ∨
  759 ≤ s.pc ∧ s.pc ≤ 762

theorem Addresses.step (h : Active D t) (a : Addresses t s) (route : Route s)
    (before : s.pc ≠ 762) (step : Valid (S.prog.env t) s r z)
    (pass : r.fails = false) : Addresses t z ∧ Route z := by
  by_cases lt : s.pc < 134
  · have lo : 30 ≤ s.pc := by unfold Route at route; omega
    obtain ⟨grow,hi,a'⟩ := advance h lo lt a step pass
    exact ⟨a',.inl ⟨lo.trans grow.le,hi⟩⟩
  have hi : 97 ≤ s.pc := by omega
  have hp := fun l (eq : s.pc = l) (bound : Nat.blt l 3164 = true) =>
    factsAt h eq bound (g:=(backward.line l).1) (op:=(backward.line l).2) rfl step
  have get {o : AluOp} {pc d j v : Nat}
      (eq : s.pc = pc) (code : backward.line pc = (none,.alu o d [.reg 38,.imm j]))
      (arity : 2 = o.arity) (sure : o.unspec [12,j] = none)
      (value : o.apply [12,j] = v) : z.regs d = some v := by
    have bound : s.pc < 3164 := by unfold Route at route; omega
    exact write h (Nat.blt_eq.mpr bound) (eq.symm ▸ code) a.role arity sure value step
  have pcNext {pc n : Nat} (eq : s.pc = pc) (bound : Nat.blt pc 3164 = true)
      (go : nextPc (S.prog.env t) s (backward.line pc).1 (backward.line pc).2 =
          some n) : z.pc = n := by
    exact Option.some.inj (((hp pc eq bound).pc pass).symm.trans go)
  rcases route with b|⟨eq,q⟩|eq|⟨eq,q⟩|eq|⟨eq,q⟩|eq|⟨eq,q⟩|b
  · have eq : s.pc = 134 := by omega
    refine ⟨fixed (hp 134 eq rfl) rfl hi a,.inr (.inl ⟨?_,?_⟩)⟩
    · exact pcNext eq rfl (congrArg (fun x => some (x+1)) eq)
    exact get eq rfl rfl rfl rfl
  · refine ⟨fixed (hp 135 eq rfl) rfl hi a,.inr (.inr (.inl ?_))⟩
    apply pcNext eq rfl
    change nextPc _ s (some (104,true)) (.bra 139) = _
    simp [nextPc,Guard.eval,TState.val,q,eq]
  · refine ⟨fixed (hp 136 eq rfl) rfl hi a,.inr (.inr (.inr (.inl ⟨?_,?_⟩)))⟩
    · exact pcNext eq rfl (congrArg (fun x => some (x+1)) eq)
    exact get eq rfl rfl rfl rfl
  · refine ⟨fixed (hp 137 eq rfl) rfl hi a,.inr (.inr (.inr (.inr (.inl ?_))))⟩
    apply pcNext eq rfl
    change nextPc _ s (some (105,true)) (.bra 192) = _
    simp [nextPc,Guard.eval,TState.val,q]
  · refine ⟨fixed (hp 192 eq rfl) rfl hi a,?_⟩
    have e : z.pc = 193 := pcNext eq rfl (congrArg (fun x => some (x+1)) eq)
    have v : z.regs 142 = some 1 := get eq rfl rfl rfl rfl
    simp [Route,e,v]
  · refine ⟨fixed (hp 193 eq rfl) rfl hi a,?_⟩
    have e : z.pc = 757 := by
      apply pcNext eq rfl
      change nextPc _ s (some (142,true)) (.bra 757) = _
      simp [nextPc,Guard.eval,TState.val,q]
    simp [Route,e]
  · refine ⟨fixed (hp 757 eq rfl) rfl hi a,?_⟩
    have e : z.pc = 758 := pcNext eq rfl (congrArg (fun x => some (x+1)) eq)
    have v : z.regs 651 = some 0 := get eq rfl rfl rfl rfl
    simp [Route,e,v]
  · refine ⟨fixed (hp 758 eq rfl) rfl hi a,?_⟩
    have e : z.pc = 759 := by
      apply pcNext eq rfl
      change nextPc _ s (some (651,true)) (.bra 1610) = _
      simp [nextPc,Guard.eval,TState.val,q,eq]
    simp [Route,e]
  rcases (show s.pc = 759 ∨ s.pc = 760 ∨ s.pc = 761 by omega) with eq|eq|eq <;>
    exact ⟨fixed (hp _ eq rfl) rfl hi a,by
      have e : z.pc = s.pc+1 := pcNext eq rfl rfl
      unfold Route
      omega⟩

theorem Addresses.barrier (h : Active D t) (a : Addresses t s) (pc : s.pc = 762)
    (step : Valid (S.prog.env t) s r z) (pass : r.fails = false) :
    z.pc = 763 ∧ Addresses t z := by
  have facts := factsAt h pc rfl (g:=none) (op:=.bar (.imm 5) (.imm 416) .sync) rfl step
  exact ⟨(Option.some.inj (facts.pc pass)).symm.trans (congrArg (·+1) pc),
    fixed facts rfl (by omega) a⟩

theorem Addresses.handle (h : Active D t) (a : Addresses t s) (pc : s.pc = 763)
    (step : Valid (S.prog.env t) s r z) (pass : r.fails = false) :
    z.pc = 764 ∧ Knows z (sharedRegs t) := by
  have facts := factsAt h pc rfl (g:=none)
    (op:=.ld .weak (.sp .shared) 4 [654] (.disp 32 32 288)) rfl step
  have eq : z.pc = 764 :=
    (Option.some.inj (facts.pc pass)).symm.trans (congrArg (·+1) pc)
  exact ⟨eq,(fixed facts rfl (by omega) a).knows (by omega)⟩

end Lachesis.Backward.Main.Handle
#print axioms Lachesis.Backward.Main.Handle.Addresses.step
