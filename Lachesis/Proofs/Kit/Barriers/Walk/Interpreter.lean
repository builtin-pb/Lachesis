import Proofs.Kit.Barriers.Phase.Packets
import Proofs.Kit.Flow.Rewrite
import Proofs.Kit.Warp.Slots

/-!
# Symbolic control on the same instruction slice

A client can compute the guards instead of supplying directions.
Restore branch inputs for liveness and keep the handle of a query.
Retain only the new external inputs and reductions the client uses.
The phase operands themselves still have to be literal.
-/

namespace Lachesis.Flow.Barriers.Walk

open Exec.Protocol

def prepare (code : List Line) (fuel : Nat) : Option Program := do
  let info ← code.mapM fun x => do
    let u ← uses x.2
    match x.2 with
    | .clcQuery _ a .. => return { u with inputs := [a] }
    | _ => return u
  let p := code.toArray
  let sites ← Program.backward (fun _ => false) p info.toArray fuel
  let a := Program.mk p sites
  guard a.checked
  return a

structure Frame where
  pc : Nat
  kept : Bindings
  deriving DecidableEq, Repr

def retain (p : Program) (pc : Nat) (b : Bank) : Bindings :=
  (p.sites[pc]?.getD {}).live.toList.filterMap fun d => (b[d]?).map (d,·)

/-- A new piece of data can be made available at a checked offset
(in number of acquires) inside a single transition. -/
structure InputsAt where
  parameters : Nat → Nat → Nat → Term
  pair : Nat → Option (Term × Term) := fun _ => none
  rules : Rules := []

def queryBank (reduce : Term → Term) (window : Nat) (b : Bank) (d : Nat)
    (src : Src Nat) (ok : Nat) (fld : Option (Nat × Nat)) : Bank :=
  let (lo,w) := fld.getD (ok,1)
  match read reduce window b src with
  | some v => b.insert d (part reduce v lo w)
  | none => b.erase d

def assign (a : InputsAt) (inp : Inputs) (b : Bank) (pc turns : Nat) (i : Instr Nat) : Bank :=
  let reduce := simplify a.rules
  match silent reduce inp.window pc b i with
  | some (_,b') => b'
  | none =>
    match i with
    | .ld .weak (.sp .param) k ds (.imm x) =>
      write b ds ((List.range ds.length).map fun j => some (a.parameters x j k))
    | .ld .weak (.sp .shared) 8 [l,h] _ =>
      match a.pair turns with
      | some (x,y) => (b.insert l (some x)).insert h (some y)
      | none => revise inp b pc i
    | .clcQuery d src ok fld => queryBank reduce inp.window b d src ok fld
    | _ => revise inp b pc i

inductive Failure
  | timeout (pc : Nat)
  | missing (pc : Nat)
  | guard (pc : Nat) (t : Option Value)
  | operand (pc : Nat) (i : Instr Nat)
  | unmatched (pc : Nat) (expected got : List Pulse)
  | closed (pc : Nat)
  deriving Repr

def select (p : Program) (a : InputsAt) (inp : Inputs) (b : Bank) (pc turns : Nat) :
    Except Failure Tick :=
  match p.code[pc]? with
  | none => .error (.missing pc)
  | some (g,i) =>
    match branch b g with
    | none => .error (.guard pc (g.bind fun z => b[z.1]?))
    | some false => .ok ⟨pc+1,b,[],false⟩
    | some true =>
      match (uses i).bind (fun u => u.checked inp (g,i) (constant inp b)) with
      | some ps => .ok ⟨dest p.code.size pc i,assign a inp b pc turns i,ps,i matches .exit⟩
      | none => .error (.operand pc i)

def advance (p : Program) (a : InputsAt) (inp : Inputs) (pc : Nat) (b : Bank) (turns : Nat) : Except Failure Tick :=
  match p.sites[pc]? with
  | none => .error (Failure.missing pc)
  | some s => select p a inp (if s.active then b else bank (retain p s.next b)) s.next turns

def count (word : LocalWord) (ps : List Pulse) :=
  (ps.filter (waitsOn word)).length

/-- Match the entire projection expected by the lane, including
initialization. On the last transition actually leave the program. -/
def replay (p : Program) (a : InputsAt) (inp : Inputs) (word : LocalWord) (last : Bool) :
    Nat → Nat → Bank → Nat → List Pulse → Except Failure Frame
  | 0,pc,_,_,_ => .error (.timeout pc)
  | fuel+1,pc,b,turns,left =>
    if left.isEmpty && !last then .ok ⟨pc,retain p pc b⟩ else
    match advance p a inp pc b turns with
    | .error z => .error z
    | .ok tick =>
      if tick.got ++ left.drop tick.got.length != left then .error (.unmatched pc left tick.got) else
      if tick.exits then
        if last && tick.got == left then .ok ⟨p.code.size,[]⟩ else .error (.closed pc)
      else replay p a inp word last fuel tick.next tick.bank (turns + count word tick.got)
        (left.drop tick.got.length)

end Lachesis.Flow.Barriers.Walk

/-! ## Parameter variables under a fixed stride ABI -/

namespace Lachesis.Flow.Barriers.Walk

open Front

def parameter (x j k : Nat) := Term.var (1024 + Nat.pair x (Nat.pair j k))

def valuation (ℓ : KLaunch) (stride : Nat) (v : Valuation) : Valuation :=
  fun i => if i < 1024 then v i else
    let (x,z) := Nat.unpair (i-1024)
    let (j,k) := Nat.unpair z
    ℓ.args.getD (x/stride-1) 0 / 256^(x%stride+j*k) % 256^k

@[simp] theorem parameter_eval (ℓ : KLaunch) (stride : Nat) (v : Valuation) (x j k : Nat) :
    (parameter x j k).eval (valuation ℓ stride v) = ℓ.args.getD (x/stride-1) 0 / 256^(x%stride+j*k) % 256^k := by
  simp [parameter,Term.eval,valuation]

end Lachesis.Flow.Barriers.Walk

/-! ## Prove the register effects of each symbolic control instruction -/

namespace Lachesis.Flow.Barriers.Walk

variable {L : Type} {e : Env Nat L} {s u : State} {r : StepOut L}
    {a : InputsAt} {b : Bank} {ρ : Valuation} {inp : Inputs} {turns : Nat} {i : Instr Nat}

/-- Evidence is local to one live, executed, selected instruction. The answer to a
pair load need only be identified where the checker demands it. -/
structure Data (a : InputsAt) (ρ : Valuation) (e : Env Nat L) (inp : Inputs)
    (turns : Nat) (s : State) (i : Instr Nat) (u : State) : Prop where
  answer : Reply e inp s i u
  param : ∀ {x ds k}, i = .ld .weak (.sp .param) k ds (.imm x) →
    Results ρ s u ds ((List.range ds.length).map fun j => some (a.parameters x j k))
  pair : ∀ {l h src x y}, i = .ld .weak (.sp .shared) 8 [l,h] src →
    a.pair turns = some (x,y) → u.regs = ((s.set l (x.eval ρ)).set h (y.eval ρ)).regs

private theorem query {d src ok fld} (ht : Took e s (.clcQuery d src ok fld) r u) :
    ∃ n, s.val e src = some n ∧
      u.regs = (s.set d (bits n (fld.getD (ok,1)).1 (fld.getD (ok,1)).2)).regs := by
  obtain ⟨⟨⟩,h⟩ := ht
  cases fld with
  | none =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨n,hn,v,rfl,_,rfl⟩ := h
    exact ⟨n,hn,by simp [TState.adv,Nat.toNat_testBit,bits]⟩
  | some f =>
    obtain ⟨lo,w⟩ := f
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨n,hn,_,_,v,rfl,_,rfl⟩ := h
    exact ⟨n,hn,rfl⟩

theorem queryBank_holds {reduce d src ok fld}
    (hs : Sound ρ reduce) (h : Holds ρ b s) (ht : Took e s (.clcQuery d src ok fld) r u)
    (hn : ∀ j ∉ Instr.dsts (.clcQuery d src ok fld), u.regs j = s.regs j) :
    Holds ρ (queryBank reduce e.window b d src ok fld) u := by
  obtain ⟨n,hit,eq⟩ := query ht
  obtain ⟨lo,w,hh⟩ : ∃ lo w, fld.getD (ok,1) = (lo,w) := ⟨_,_,rfl⟩
  simp only [hh,queryBank] at eq ⊢
  split
  · rename_i val hv
    obtain ⟨m,hm,hv⟩ := h.read (e := e) hs hv
    obtain rfl := Option.some.inj (hit.symm.trans hm)
    exact (h.set (part_fits hs hv _ _) d).change eq
  intro j v hj
  simp only [Std.TreeMap.getElem?_erase, Std.compare_eq_iff_eq] at hj
  by_cases ne : d = j
  · simp [ne] at hj
  rw [hn j (by simp [Instr.dsts,Ne.symm ne])]
  exact h (by simpa [ne] using hj)

theorem assign_holds (hw : inp.window = e.window) (h : Holds ρ b s)
    (good : Rules.Correct ρ a.rules) (ht : Took e s i r u)
    (reply : Data a ρ e inp turns s i u)
    (hn : ∀ d ∉ Instr.dsts i, u.regs d = s.regs d) :
    Holds ρ (assign a inp b s.pc turns i) u := by
  have other := revise_holds hw h ht reply.answer hn
  dsimp only [assign]
  cases hs : silent (simplify a.rules) inp.window s.pc b i with
  | some v =>
    obtain ⟨q,b'⟩ := v
    rw [hw] at hs
    exact ((silent_ok (e := e) good.sound h hs).2 _ _ ht).2.2.2
  | none =>
    simp only
    split
    · exact reply.param rfl _ h
    · split
      · exact ((h.set (fits_term.mpr rfl) _).set (fits_term.mpr rfl) _).change
          (reply.pair rfl (by assumption))
      exact other
    · rename_i d src ok fld
      rw [hw]
      exact queryBank_holds good.sound h ht hn
    exact other

end Lachesis.Flow.Barriers.Walk
