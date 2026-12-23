import Proofs.Snapshot.Fp4Gemm.Static.Carry
import Proofs.Snapshot.Fp8Gemm.Defined.Writes
import Proofs.Snapshot.Shared.Project.Compile
import Proofs.Kit.Warp.LaneStep

/-! # A symbolic run between two lines

`walk` follows the code from a line to the end of the line `last`, with registers holding terms (`Bank`). It logs each line
it passes and, where the line emits events, the instruction with its operands as terms. The caller may name a computed value
anew (`cut`), says what calls leave in registers (`reply`) and which way a branch on an unknown word goes (`choose`); what this
assumes of the words is noted (`cuts`, `facts`), for the caller to prove. -/
namespace Lachesis.Static
open Flow Warp Project

structure Config where
  /-- The code's length, where an exit goes. -/
  size : Nat
  window : Nat
  /-- A shorter term for what the line computes. -/
  cut : Nat → Option Term := fun _ => none
  /-- What a call leaves in the registers it writes, as far as the caller knows it. -/
  reply : Nat → Instr Term → List Value := fun _ _ => []
  choose : Nat → Option Bool := fun _ => none

/-- A passed line: the call it makes, if any. -/
structure Entry where
  pc : Nat
  op : Option (Instr Term) := none

/-- What was assumed of words: which way a branch on one goes, and that two are equal. -/
structure Owed where
  facts : List (Term × Bool) := []
  cuts : List (Term × Term) := []

def Owed.Paid (w : Owed) (ρ : Valuation) : Prop :=
  (∀ p ∈ w.facts, (p.1.eval ρ != 0) = p.2) ∧ ∀ p ∈ w.cuts, p.1.eval ρ = p.2.eval ρ

structure Leg where
  log : List Entry
  /-- The line after the last. -/
  next : Nat
  /-- The registers asked for, there. -/
  regs : Fields
  owed : Owed

/-- An operand as a term. One whose value has none is left as its register, `shared d` (`shut`). -/
def operand (cfg : Config) (b : Bank) (a : Src Nat) : Option (Src Term) :=
  match read id cfg.window b a, a with
  | some (some t), _ => some (.reg t)
  | some none, .reg d => some (.shared d)
  | _, _ => none

def set (b : Bank) : List Nat → List Value → Bank
  | [], _ => b
  | d :: ds, vs => set (b.insert d vs.head?.join) ds vs.tail

def direct (cfg : Config) (pc : Nat) (b : Bank) : Guard Nat → Option (Bool × List (Term × Bool))
  | none => some (true,[])
  | some (d,pos) => match b[d]? with
    | some (some (.lit n)) => some ((n != 0) == pos,[])
    | some (some t) => (cfg.choose pc).map fun on => (on,[(t,on == pos)])
    | _ => none

/-- Instructions known to give every register they write a value (`gives`), each once. -/
def fills (i : Instr Nat) : Bool :=
  decide (Instr.dsts i).Nodup && ((Instr.dsts i).isEmpty || (Project.Defined.uses i).isSome || i matches .createPolicy ..)

/-- The register an instruction computes, under the term the caller has for it. -/
def rename (cfg : Config) (pc : Nat) (b : Bank) (i : Instr Nat) : Option (Bank × List (Term × Term)) :=
  match cfg.cut pc, i with
  | none, _ => some (b,[])
  | some t, .alu _ d _ => match b[d]? with
    | some (some u) => some (b.insert d (some t),[(u,t)])
    | _ => none
  | some _, _ => none

/-- A line that emits nothing: where it goes and the registers there. A float operation can always round (`supports`), and
its result stays without a term. -/
def quiet (cfg : Config) (pc : Nat) (b : Bank) (i : Instr Nat) : Option (Nat × Bank) :=
  match silent id cfg.window pc b i, i with
    | some p, _ => some p
    | none, .alu o d xs => do
      guard (xs.length = o.arity ∧ o.supports AluOp.bounded)
      let _ ← xs.mapM (read id cfg.window b)
      return (pc+1,b.insert d none)
    | none, _ => none

/-- One line: where it goes, the registers there, the call and what is assumed. -/
def move (cfg : Config) (pc : Nat) (b : Bank) (l : Line) : Option (Nat × Bank × Option (Instr Term) × Owed) := do
  let (on,facts) ← direct cfg pc b l.1
  if !on then return (pc+1,b,none,⟨facts,[]⟩)
  match quiet cfg pc b l.2 with
  | some (q,b') => do
    let (b'',cuts) ← rename cfg pc b' l.2
    return (q,b'',none,⟨facts,cuts⟩)
  | none =>
    guard (fills l.2)
    let j ← carry .lit (operand cfg b) l.2
    return (if l.2 matches .exit then cfg.size else pc+1,set b (Instr.dsts l.2) (cfg.reply pc j),some j,⟨facts,[]⟩)

/-- The lines from `pc` to `last`, and then the registers `out`. -/
def walk (cfg : Config) (code : Nat → Option Line) (last : Nat) (out : List Nat) : Nat → Nat → Bank → Option Leg
  | 0, _, _ => none
  | n+1, pc, b => do
    let (q,b',op,owed) ← move cfg pc b (← code pc)
    if pc = last then return ⟨[⟨pc,op⟩],q,← retain b' out,owed⟩
    let r ← walk cfg code last out n q b'
    return ⟨⟨pc,op⟩ :: r.log,r.next,r.regs,⟨owed.facts ++ r.owed.facts,owed.cuts ++ r.owed.cuts⟩⟩

/-! ## What the log says of a trace -/

variable {L : Type} {e : Env Nat L} {s z : State} {r : StepOut L} {ρ : Valuation} {b b' : Bank} {cfg : Config}
  {pc q : Nat} {op : Option (Instr Term)} {facts : List (Term × Bool)} {owed : Owed} {g : Guard Nat} {i : Instr Nat}

/-- The number of an operand of a logged call. -/
def shut (ρ : Valuation) (s : State) : Src Term → Option (Src Nat)
  | .reg t => some (.imm (t.eval ρ))
  | .shared d => some (.imm ((s.regs d).getD 0))
  | _ => none

/-- A logged call as it is made at a state: every operand its number. -/
def made (j : Instr Term) (ρ : Valuation) (s : State) : Option (Instr Nat) := carry (Term.eval ρ) (shut ρ s) j

/-- The call's outcome is what the caller said. -/
def Said (ds : List Nat) (vs : List Value) (ρ : Valuation) (z : State) : Prop :=
  ∀ (k d : Nat) (t : Term), ds[k]? = some d → vs[k]? = some (some t) → z.regs d = some (t.eval ρ)

private theorem operand_val (hw : cfg.window = e.window) (hs : Sound ρ id) (hb : Holds ρ b s) {a : Src Nat}
    {x : Src Nat} (h : (operand cfg b a).bind (shut ρ s) = some x) : s.val e a = s.val e x := by
  unfold operand at h
  cases got : read id cfg.window b a with
  | none => simp [got] at h
  | some v =>
    rw [hw] at got
    obtain ⟨n,hn,fit⟩ := hb.read (e := e) hs got
    cases v with
    | some t =>
      simp only [hw,got,Option.bind_some,shut,Option.some.injEq] at h
      subst x
      rw [hn,fits_term.mp fit]; rfl
    | none =>
      cases a <;> simp only [hw,got,Option.bind_some,Option.bind_none,shut,Option.some.injEq,reduceCtorEq] at h
      subst x
      have : s.regs _ = some n := hn
      simp only [TState.val,this,Option.getD_some]

private theorem made_took (hw : cfg.window = e.window) (hs : Sound ρ id) (hb : Holds ρ b s) {j : Instr Term}
    (h : carry .lit (operand cfg b) i = some j) :
    ∃ c, made j ρ s = some c ∧ Instr.dsts c = Instr.dsts i ∧ ∀ r z, Took e s i r z ↔ Took e s c r z := by
  have both : made j ρ s = carry id (fun a => (operand cfg b a).bind (shut ρ s)) i := by
    rw [made,carry_comp h]; rfl
  obtain ⟨c,hc⟩ : ∃ c, made j ρ s = some c := by
    refine both ▸ carry_total (fun a x hx => ?_) h
    clear hw both
    unfold operand at hx
    split at hx <;> cases hx
    · exact ⟨_,by simp only [operand, *, Option.bind_some, shut]; rfl⟩
    · exact ⟨_,by simp only [operand, *, Option.bind_some, shut]; rfl⟩
  exact ⟨c,hc,(carry_writes (both ▸ hc)).trans (List.map_id _),fun r z => carry_took (fun a x => operand_val hw hs hb) (both ▸ hc)⟩

theorem holds_call {ds : List Nat} {vs : List Value} (hb : Holds ρ b s) (frame : ∀ d ∉ ds, z.regs d = s.regs d)
    (have' : ∀ d ∈ ds, (z.regs d).isSome) (said : Said ds vs ρ z) (one : ds.Nodup) : Holds ρ (set b ds vs) z := by
  suffices gen : ∀ (ds : List Nat) (vs : List Value) (b : Bank), ds.Nodup → (∀ d ∈ ds, (z.regs d).isSome) → Said ds vs ρ z →
      (∀ d v, d ∉ ds → b[d]? = some v → ∃ n, z.regs d = some n ∧ Fits ρ v n) → Holds ρ (set b ds vs) z from
    gen ds vs b one have' said fun d v no hit => by rw [frame d no]; exact hb hit
  intro ds
  induction ds with
  | nil => intro vs b _ _ _ rest d v hit; exact rest d v (by simp) hit
  | cons a ds ih =>
    intro vs b one have' said rest
    rw [set]
    refine ih _ _ (List.nodup_cons.mp one).2 (fun d m => have' d (.tail _ m)) (fun k d t hd hv => ?_) ?_
    · exact said (k+1) d t (by simpa using hd) (by cases vs <;> simp_all)
    intro d v no hit
    rw [Std.TreeMap.getElem?_insert] at hit
    split at hit
    · rename_i eq
      obtain rfl : a = d := by simpa using eq
      obtain ⟨n,hn⟩ := Option.isSome_iff_exists.mp (have' a (.head _))
      refine ⟨n,hn,fun t ht => ?_⟩
      cases hit
      have := said 0 a t rfl (by cases vs with | nil => simp at ht | cons v vs => simp at ht ⊢; exact ht)
      rw [hn] at this; exact (Option.some.inj this).symm
    · rename_i ne
      exact rest d v (by simp only [List.mem_cons,not_or]; exact ⟨fun eq => ne (by simp [eq]),no⟩) hit

/-- A call gives every register it writes a value. -/
private theorem gives [DecidableEq L] (known : fills i) (run : Took e s i r z) (ok : z.fault = false) {d : Nat}
    (hit : d ∈ Instr.dsts i) : (z.regs d).isSome := by
  simp only [fills,Bool.and_eq_true,Bool.or_eq_true,List.isEmpty_iff] at known
  rcases known.2 with (none' | known) | made
  · rw [none'] at hit; cases hit
  · exact Project.Defined.written known run ok hit
  split at made <;> try cases made
  obtain ⟨n,h⟩ := run
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
  obtain ⟨_,_,_,_,_,rfl⟩ := h
  simp only [Instr.dsts,List.mem_singleton] at hit
  simp [TState.adv,TState.set,hit]

theorem direct_ok {on : Bool} (hb : Holds ρ b s) (h : direct cfg pc b g = some (on,facts))
    (true' : ∀ p ∈ facts, (p.1.eval ρ != 0) = p.2) : g.eval e s = some on := by
  unfold direct at h
  split at h
  · cases h; rfl
  rename_i d pos
  split at h
  · rename_i n hd
    obtain ⟨m,hm,fit⟩ := hb hd
    cases h
    obtain rfl : n = m := fits_term.mp fit
    simp [Guard.eval,TState.val,hm]
  · rename_i t _ hd
    obtain ⟨m,hm,fit⟩ := hb hd
    obtain ⟨on',_,eq⟩ := Option.map_eq_some_iff.mp h
    cases eq
    have := true' _ (.head _)
    rw [fits_term.mp fit] at this
    simp only [Guard.eval,TState.val,hm,Option.map_some,Option.some.injEq,this]
    cases on <;> cases pos <;> rfl
  · cases h

/-- What the walk says of a line without a call. -/
def Quiet (e : Env Nat L) (ρ : Valuation) (q : Nat) (b : Bank) (s : State) : Prop :=
  Ready e s ∧ ∀ r z, Valid e s r z → r = ⟨[],[]⟩ ∧ z.pc = q ∧ z.fault = false ∧ Holds ρ b z

/-- What it says of a call. -/
def Calls (e : Env Nat L) (ρ : Valuation) (q : Nat) (b : Bank) (vs : List Value) (j : Instr Term) (s : State) : Prop :=
  ∃ i c, (∃ g, e.code[s.pc]? = some (g,i) ∧ g.eval e s = some true) ∧ made j ρ s = some c ∧ (∀ r z, Valid e s r z ↔ Took e s c r z) ∧
    ∀ r z, Valid e s r z → z.fault = false → Said (Instr.dsts c) vs ρ z → z.pc = q ∧ Holds ρ b z

theorem quiet_ok (hw : cfg.window = e.window) (hb : Holds ρ b s) (h : quiet cfg s.pc b i = some (q,b')) :
    Can e s i ∧ ∀ r z, Took e s i r z → r = ⟨[],[]⟩ ∧ z.pc = q ∧ z.fault = s.fault ∧ Holds ρ b' z := by
  have hs : Sound ρ id := fun _ => rfl
  unfold quiet at h
  split at h
  · rename_i _ hq
    cases h; rw [hw] at hq; exact silent_ok hs hb hq
  · rename_i o d xs _
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨_,hg,_,hx,rfl,rfl⟩ := h
    obtain ⟨size,able⟩ := (Option.guard_eq_some' _).mp hg
    rw [hw] at hx
    obtain ⟨ns,hn,_⟩ := hb.reads (e := e) hs hx
    obtain ⟨m,hm⟩ := o.exists_result able ns
    refine ⟨⟨m,⟨[],[]⟩,(s.set d m).adv,?_⟩,?_⟩
    · simp [Instr.step,hn,guard,size,hm]
    rintro r z ⟨n,h⟩
    simp only [Instr.step,hn,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨_,_,rfl,rfl⟩ := h
    exact ⟨rfl,rfl,rfl,(hb.set (fits_unknown _ _) d).adv⟩
  · cases h

theorem move_ok [DecidableEq L] (hw : cfg.window = e.window) (hn : cfg.size = e.code.length)
    (site : e.code[s.pc]? = some (g,i)) (hf : s.fault = false) (hb : Holds ρ b s)
    (h : move cfg s.pc b (g,i) = some (q,b',op,owed))
    (paid : owed.Paid ρ) :
    match op with
    | none => Quiet e ρ q b' s
    | some j => Calls e ρ q b' (cfg.reply s.pc j) j s := by
  have hs : Sound ρ id := fun _ => rfl
  unfold move at h
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists] at h
  obtain ⟨on,fs,hg,h⟩ := h
  cases on with
  | false =>
    cases h
    have shut := direct_ok (e := e) hb hg paid.1
    obtain ⟨can,all⟩ := skip site shut hf
    refine ⟨⟨_,_,can⟩,fun r z v => ?_⟩
    obtain ⟨rfl,rfl⟩ := all r z v
    exact ⟨rfl,rfl,hf,hb.adv⟩
  | true =>
    simp only [Bool.not_true,Bool.false_eq_true,ite_false] at h
    split at h
    · rename_i q' b'' hq
      simp only [Option.bind_eq_some_iff,Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨b₃,cuts,hc,rfl,rfl,rfl,rfl⟩ := h
      have fire := direct_ok (e := e) hb hg paid.1
      obtain ⟨can,all⟩ := quiet_ok hw hb hq
      refine ⟨can.valid site fire hf,fun r z v => ?_⟩
      obtain ⟨a,c,d,f⟩ := all r z (took site fire hf v)
      refine ⟨a,c,d.trans hf,?_⟩
      unfold rename at hc
      split at hc
      · cases hc; exact f
      · rename_i t _ dst _ _
        split at hc <;> cases hc
        rename_i u hu
        obtain ⟨n,hn,fit⟩ := f hu
        intro x v hx
        rw [Std.TreeMap.getElem?_insert] at hx
        split at hx
        · rename_i eq
          obtain rfl : dst = x := by simpa using eq
          cases hx
          exact ⟨n,hn,fits_term.mpr ((paid.2 _ (.head _)).symm.trans (fits_term.mp fit))⟩
        · exact f hx
      · cases hc
    simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨_,hk,j,hj,rfl,rfl,rfl,rfl⟩ := h
    have full := (Option.guard_eq_some' _).mp hk
    have fire := direct_ok (e := e) hb hg paid.1
    obtain ⟨c,hc,dest,same⟩ := made_took hw hs hb hj
    have on (r z) : Valid e s r z ↔ Took e s i r z := by
      constructor
      · exact took site fire hf
      · rintro ⟨x,hx⟩
        unfold Valid; rw [site]
        exact ⟨x,by simp [step,hf,fire,hx]⟩
    refine ⟨i,c,⟨g,site,fire⟩,hc,fun r z => (on r z).trans (same r z),fun r z v ok said => ?_⟩
    rw [dest] at said
    obtain ⟨_,g',i',site',f⟩ := stepFacts v
    obtain ⟨rfl,rfl⟩ : g' = g ∧ i' = i := by rw [site] at site'; cases site'; exact ⟨rfl,rfl⟩
    refine ⟨?_,holds_call hb (f.regs ok) (fun d => gives full ((on r z).mp v) ok) said
      (by simp only [fills,Bool.and_eq_true,decide_eq_true_eq] at full; exact full.1)⟩
    have next := f.pc ok
    unfold nextPc at next
    rw [fire] at next
    cases i' <;> first
      | exact (Option.some.inj next).symm
      | exact (Option.some.inj next).symm.trans hn.symm
      | cases hj

/-! ## The walk along a trace -/

variable {rs : List (StepOut L)} (x : Trace e rs)

/-- Record `m` is there and valid, and its outcome is what the caller said. -/
def Good (cfg : Config) (ρ : Valuation) (a : Entry) (m : Nat) : Prop :=
  ∃ r, rs[m]? = some r ∧ Valid e (x.st m) r (x.st (m+1)) ∧ (x.st (m+1)).fault = false ∧
    ∀ j i, a.op = some j → made j ρ (x.st m) = some i → Said (Instr.dsts i) (cfg.reply a.pc j) ρ (x.st (m+1))

/-- A state is at a logged line: a line without a call steps and emits nothing; at a call the thread steps as the call with
its operands' numbers does. -/
def At (e : Env Nat L) (ρ : Valuation) (a : Entry) (s : State) : Prop :=
  s.pc = a.pc ∧ s.fault = false ∧ match a.op with
    | none => Ready e s ∧ ∀ r z, Valid e s r z → r = ⟨[],[]⟩
    | some j => ∃ i c, (∃ g, e.code[s.pc]? = some (g,i) ∧ g.eval e s = some true) ∧ made j ρ s = some c ∧
        ∀ r z, Valid e s r z ↔ Took e s c r z

theorem walk_ok [DecidableEq L] (hw : cfg.window = e.window) (hn : cfg.size = e.code.length)
    {last n k : Nat} {out : List Nat} {leg : Leg} (hf : (x.st k).fault = false) (hb : Holds ρ b (x.st k))
    (h : walk cfg (e.code[·]?) last out n (x.st k).pc b = some leg) (paid : leg.owed.Paid ρ) :
    (∀ j a, leg.log[j]? = some a → (∀ m < j, ∀ a, leg.log[m]? = some a → Good x cfg ρ a (k+m)) → At e ρ a (x.st (k+j))) ∧
      ((∀ m a, leg.log[m]? = some a → Good x cfg ρ a (k+m)) → (x.st (k+leg.log.length)).pc = leg.next ∧
        (x.st (k+leg.log.length)).fault = false ∧ FitsFields ρ leg.regs (x.st (k+leg.log.length))) := by
  induction n generalizing k b leg with
  | zero => cases h
  | succ n ih =>
    simp only [walk,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists] at h
    obtain ⟨g,i,site,q,b',op,owed,hm,h⟩ := h
    have first : owed.Paid ρ := by
      split at h
      · obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
        cases h; exact paid
      · obtain ⟨r,_,h⟩ := Option.bind_eq_some_iff.mp h
        cases h
        exact ⟨fun p hp => paid.1 p (List.mem_append_left _ hp),fun p hp => paid.2 p (List.mem_append_left _ hp)⟩
    have step := move_ok hw hn site hf hb hm first
    have here : At e ρ ⟨(x.st k).pc,op⟩ (x.st k) := by
      refine ⟨rfl,hf,?_⟩
      cases op with
      | none => exact ⟨step.1,fun r z v => (step.2 r z v).1⟩
      | some j => obtain ⟨i,c,a,b,d,_⟩ := step; exact ⟨i,c,a,b,d⟩
    have next (good : Good x cfg ρ ⟨(x.st k).pc,op⟩ k) :
        (x.st (k+1)).pc = q ∧ (x.st (k+1)).fault = false ∧ Holds ρ b' (x.st (k+1)) := by
      obtain ⟨r,_,v,ok,said⟩ := good
      cases op with
      | none => exact (step.2 r _ v).2
      | some j =>
        obtain ⟨i',c,_,hc,_,after⟩ := step
        obtain ⟨a,b⟩ := after r _ v ok (said j c rfl hc)
        exact ⟨a,ok,b⟩
    split at h
    · obtain ⟨regs,hr,h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      refine ⟨fun j a hj _ => ?_,fun good => ?_⟩
      · cases j with
        | zero => cases hj; exact here
        | succ j => simp at hj
      obtain ⟨a,b,c⟩ := next (good 0 _ rfl)
      exact ⟨a,b,retain_ok c hr⟩
    obtain ⟨rest,hr,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    have more (good : Good x cfg ρ ⟨(x.st k).pc,op⟩ k) := by
      obtain ⟨hq,hf',hb'⟩ := next good
      exact ih hf' hb' (by rw [hq]; exact hr)
        ⟨fun p hp => paid.1 p (List.mem_append_right _ hp),fun p hp => paid.2 p (List.mem_append_right _ hp)⟩
    refine ⟨fun j a hj good => ?_,fun good => ?_⟩
    · cases j with
      | zero => cases hj; exact here
      | succ j =>
        have := (more (good 0 (Nat.succ_pos _) _ rfl)).1 j a hj fun m lt a ha => by
          have := good (m+1) (Nat.succ_lt_succ lt) a ha
          rwa [show k+(m+1) = k+1+m by omega] at this
        rwa [show k+1+j = k+(j+1) by omega] at this
    · have := (more (good 0 _ rfl)).2 fun m a ha => by
        have := good (m+1) a ha
        rwa [show k+(m+1) = k+1+m by omega] at this
      rwa [show k+1+rest.log.length = k+(rest.log.length+1) by omega] at this

end Lachesis.Static
