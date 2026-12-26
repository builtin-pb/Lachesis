import Proofs.Kit.Flow.Port

/-!
# A checked path between two cuts

The executable checker runs in increasing program-counter order and returns on leaving the interval or on a back edge. The trace retains only the operands required by the user of the path. Replies are indexed by PC and by the number of preceding calls. Each use must verify its replies on real steps. An unresolved branch is allowed only where the client supplies its direction. The path proof requires that this choice agrees with the run.
-/

namespace Lachesis.Flow

structure Call where
  tag : Tag
  args : List Term
  deriving DecidableEq, Repr

structure Config where
  window : Nat := 0
  reduce : Term → Term := id
  reply : Nat → Nat → Call → Option (List Value)
  choose : Nat → Option Bool := fun _ => none

structure Move where
  next : Nat
  bank : Bank
  call : Option Call := none
  deriving Repr

def enabled (cfg : Config) (b : Bank) (pc : Nat) (g : Guard Nat) : Option Bool := do
  if let some a := branch b g then return a
  let some (d,_) := g | none
  let _ ← b[d]?
  cfg.choose pc

def move (cfg : Config) (n pc : Nat) (b : Bank) (line : Line) (cursor : Nat := 0) : Option Move := do
  if !(← enabled cfg b pc line.1) then return ⟨pc+1, b, none⟩
  if let some (q,b') := silent cfg.reduce cfg.window pc b line.2 then
    return ⟨q,b',none⟩
  let p ← port line.2
  let ts ← request cfg.reduce cfg.window b p
  let c : Call := ⟨p.tag,ts⟩
  let vs ← cfg.reply pc cursor c
  return ⟨nextPC n pc p.tag, write b p.outputs vs, some c⟩

/-- One entry at every PC visited. A missing call denotes a step with no events. -/
abbrev Log := List (Nat × Option Call)

structure Path where
  log : Log
  next : Nat
  bank : Bank
  deriving Repr

/-- A straight interval of the program, interrupted by forward jumps within it. -/
def walk (cfg : Config) (code : Array Line) (stop : Nat) : Nat → Nat → Bank → (cursor : Nat := 0) → Option Path
  | 0, _, _, _ => none
  | fuel+1, pc, b, cursor => do
    let m ← move cfg code.size pc b (← code[pc]?) cursor
    if pc < m.next ∧ m.next < stop then
      let r ← walk cfg code stop fuel m.next m.bank (cursor + m.call.isSome.toNat)
      return { r with log := (pc,m.call) :: r.log }
    else return ⟨[(pc,m.call)],m.next,m.bank⟩

/-- All the information the checker asks the effect proof to provide at one record. -/
def AtCall {L : Type} (e : Env Nat L) (s : State) (i : Instr Nat) (ρ : Valuation)
    (c : Call) (ds : List Nat) : Prop :=
  ∃ args data, port i = some ⟨c.tag,args,data,ds⟩ ∧
    args.mapM (s.val e) = some (c.args.map (Term.eval ρ)) ∧ (data.mapM (s.val e)).isSome

def Fired {L : Type} (e : Env Nat L) (s : State) (i : Instr Nat) : Prop :=
  ∃ g, e.code[s.pc]? = some (g,i) ∧ g.eval e s = some true

def Directed {L : Type} (e : Env Nat L) (s : State) (cfg : Config) : Prop :=
  ∀ ⦃a⦄, cfg.choose s.pc = some a → ∀ ⦃g i⦄, e.code[s.pc]? = some (g,i) → g.eval e s ≠ none → g.eval e s = some a

variable {L : Type} {e : Env Nat L} {ρ : Valuation} {cfg : Config} {b : Bank} {s : State} {g : Guard Nat}
  {i : Instr Nat} {m : Move} {cursor : Nat}

theorem enabled_ok (hh : Holds ρ b s) (hc : e.code[s.pc]? = some (g,i)) (hdir : Directed e s cfg)
    {a : Bool} (h : enabled cfg b s.pc g = some a) : g.eval e s = some a := by
  unfold enabled at h
  cases he : branch b g with
  | some z =>
    rw [he] at h
    cases h
    exact hh.branch _ he
  | none =>
    rw [he] at h
    rcases g with _ | ⟨d,f⟩
    · contradiction
    obtain ⟨v,hv,ha⟩ := Option.bind_eq_some_iff.mp (show b[d]?.bind (fun _ => cfg.choose s.pc) = some a from h)
    obtain ⟨n,hn,-⟩ := hh hv
    exact hdir ha hc (by simp [Guard.eval, TState.val, hn])

/-- The local simulation. An empty call both has a step and determines a silent transition. For a real call we expose its exact precondition and continuation. -/
theorem move_ok (hwin : cfg.window = e.window) (hs : Sound ρ cfg.reduce) (hh : Holds ρ b s)
    (hc : e.code[s.pc]? = some (g,i)) (hdir : Directed e s cfg)
    (h : move cfg e.code.length s.pc b (g,i) cursor = some m) :
    (m.call = none ∧ (∃ r s', Valid e s r s') ∧
      ∀ r s', Valid e s r s' → r = ⟨[],[]⟩ ∧ s'.pc = m.next ∧ Holds ρ m.bank s') ∨
    ∃ c ds vs, m.call = some c ∧ Fired e s i ∧ AtCall e s i ρ c ds ∧
      cfg.reply s.pc cursor c = some vs ∧ m.next = nextPC e.code.length s.pc c.tag ∧ m.bank = write b ds vs := by
  unfold move at h
  obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
  have hg := enabled_ok hh hc hdir ha
  cases a with
  | false =>
    cases h
    obtain ⟨hv,ht⟩ := skip hc hg
    refine .inl ⟨rfl, ⟨_,_,hv⟩, ?_⟩
    intro r s' h
    obtain ⟨rfl,rfl⟩ := ht r s' h
    exact ⟨rfl,rfl,hh.adv⟩
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    cases hq : silent cfg.reduce cfg.window s.pc b i with
    | some x =>
      obtain ⟨q,b'⟩ := x
      rw [hq] at h
      cases h
      rw [hwin] at hq
      obtain ⟨hav,hall⟩ := silent_ok (e := e) hs hh hq
      refine .inl ⟨rfl, hav.valid hc hg, ?_⟩
      intro r s' hv
      exact hall r s' (took hc hg hv)
    | none =>
      rw [hq] at h
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨p,hp,ts,ht,vs,hv,rfl⟩ := h
      rw [hwin] at ht
      have hr := request_ok (e := e) hs hh ht
      exact .inr ⟨⟨p.tag,ts⟩, p.outputs, vs, rfl, ⟨g,hc,hg⟩, ⟨p.inputs,p.data,hp,hr⟩, hv, rfl, rfl⟩

variable {code : Array Line} {stop fuel pc : Nat} {p : Path}

theorem walk_cases (h : walk cfg code stop fuel pc b cursor = some p) :
    ∃ k line m, fuel = k+1 ∧ code[pc]? = some line ∧ move cfg code.size pc b line cursor = some m ∧
      ((pc < m.next ∧ m.next < stop ∧ ∃ r, walk cfg code stop k m.next m.bank (cursor + m.call.isSome.toNat) = some r ∧
        p = ⟨(pc,m.call) :: r.log,r.next,r.bank⟩) ∨
       ((m.next ≤ pc ∨ stop ≤ m.next) ∧ p = ⟨[(pc,m.call)],m.next,m.bank⟩)) := by
  cases fuel with
  | zero => contradiction
  | succ k =>
    simp only [walk, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨line,hl,m,hm,h⟩ := h
    refine ⟨k, line, m, rfl, hl, hm, ?_⟩
    split at h
    · rename_i hlt
      obtain ⟨r,hr,he⟩ := Option.bind_eq_some_iff.mp h
      exact .inl ⟨hlt.1,hlt.2,r,hr,(Option.some.inj he).symm⟩
    · exact .inr ⟨by omega,(Option.some.inj h).symm⟩

end Lachesis.Flow
