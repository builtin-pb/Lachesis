import Kernels.FA4Causal.Read

/-! # Applying FA4's arithmetic reader in a multi-launch environment

The scalar instructions accepted by `lineOk` see only the shared
window of their environment. Their output has no locations. This lets
us apply the single-launch proof to their effect on registers. -/

namespace Lachesis.FA4SplitContext.Partial.Read
open Front Flow
open FA4Causal (lineOk Held Same)
variable {L D : Type} {e : Env Nat L} {d : Env Nat D} {s z : State}
  {i : Instr Nat} {g : Guard Nat} {S S' : Nat}

/-- Restrict an environment to arithmetic. No location is inspected. -/
private def numeric (e : Env Nat L) : Env Nat Loc :=
  { code := e.code, tid := e.tid, window := e.window, locate := fun _ _ _ => none
    ctaSize := e.ctaSize, cluSize := e.cluSize, leader := e.leader, policy := e.policy
    bar := fun _ => .byte "" none 0, round := fun _ => .byte "" none 0
    meet := fun _ _ => .byte "" none 0 }

private theorem transfer (win : d.window = e.window) (ok : lineOk S (g,i) = some S')
    {r : StepOut L} (h : Took e s i r z) : r = ⟨[],[]⟩ ∧ Took d s i ⟨[],[]⟩ z := by
  have val : s.val d = s.val e := by funext a; cases a <;> simp [TState.val,win]
  obtain ⟨u,p,h⟩ := h
  suffices r = ⟨[],[]⟩ ∧ Instr.step d s u p i = some (⟨[],[]⟩,z) from
    ⟨this.1,u,p,this.2⟩
  unfold lineOk at ok
  split at ok <;> try contradiction
  all_goals
    cases ‹(g,i) = _›
    simp only [Instr.step,val,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at h ⊢
    grind

def atSrc (f : Nat → Nat) : Src Nat → Nat
  | .reg r => f r
  | .imm n | .shared n => n
  | .disp r w j => ofInt w (f r + j)

def fact (f : Nat → Nat) : Instr Nat → Prop
  | .alu o x as => o.gives (as.map (atSrc f)) (f x) = true
  | .approx g ftz x as => Float.Holds g ftz (as.map (atSrc f)) (f x)
  | .unpack w [x,y] a => f x = bits (atSrc f a) 0 w ∧ f y = bits (atSrc f a) w w
  | _ => True

private theorem at_val {f : Nat → Nat} (win : e.window = 0)
    (hf : ∀ r v, z.regs r = some v → f r = v) {a v} (h : z.val e a = some v) :
    atSrc f a = v := by
  cases a with
  | reg => exact hf _ _ h
  | imm => exact Option.some.inj h
  | shared => simpa [atSrc,TState.val,win] using h
  | disp r w j =>
    cases hn : z.regs r with
    | none => simp [TState.val,hn] at h
    | some n =>
      rw [atSrc,hf _ _ hn]
      simpa [TState.val,hn] using h

private theorem at_vals {f : Nat → Nat} (win : e.window = 0)
    (hf : ∀ r v, z.regs r = some v → f r = v) :
    ∀ {as : List (Src Nat)} {vs}, as.mapM (z.val e) = some vs → as.map (atSrc f) = vs
  | [], _, h => Option.some.inj h
  | a::as, _, h => by
    rw [List.mapM_cons] at h
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
    obtain ⟨v,hv,vs,hvs,rfl⟩ := h
    rw [List.map_cons,at_val win hf hv,at_vals win hf hvs]

theorem line (ok : lineOk S (g,i) = some S') (win : e.window = 0) (h : Held S s) :
    g = none ∧ Can e s i ∧ (∀ r, S.testBit r = true → S'.testBit r = true) ∧
    ∀ r z, Took e s i r z → r = ⟨[],[]⟩ ∧ z.pc = s.pc+1 ∧ z.meets = s.meets ∧
      ({ z with pc := 0, regs := fun _ => none } : State) = { s with pc := 0, regs := fun _ => none } ∧
      Held S' z ∧ Same S s z ∧ ∀ y, Same S' z y →
        ∀ f, (∀ r v, y.regs r = some v → f r = v) → fact f i := by
  obtain ⟨guard,⟨u,p,r,z,ex⟩,inc,did⟩ := FA4Causal.V.line_ok (e:=numeric e) ok h
  obtain ⟨_,u',p',ex'⟩ := transfer (e:=numeric e) (d:=e) rfl ok
    (s:=s) (r:=r) (z:=z) ⟨u,p,ex⟩
  refine ⟨guard,⟨u',p',_,_,ex'⟩,inc,?_⟩
  intro r z took
  obtain ⟨eq,took'⟩ := transfer (d:=numeric e) (e:=e) rfl ok took
  obtain ⟨_,pc,mt,rest,hz,same,left⟩ := did _ _ took'
  refine ⟨eq,pc,mt,rest,hz,same,?_⟩
  intro y hy f hf
  have l := left y hy
  have w : (numeric e).window = 0 := win
  unfold fact
  split
  ·
      obtain ⟨ns,v,args,dst,op⟩ := l
      rw [at_vals w hf args,hf _ _ dst]
      exact op
  ·
      obtain ⟨ns,v,args,dst,op⟩ := l
      rw [at_vals w hf args,hf _ _ dst]
      exact op
  ·
      obtain ⟨v,arg,lo,hi⟩ := l
      rw [at_val w hf arg,hf _ _ lo,hf _ _ hi]
      exact ⟨rfl,rfl⟩
  trivial

end Lachesis.FA4SplitContext.Partial.Read
