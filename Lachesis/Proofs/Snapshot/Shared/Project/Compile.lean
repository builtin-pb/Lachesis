import Proofs.Snapshot.Shared.Project.Law

/-!
# Residualizing a path

The code of an instruction remains the model's code. A client supplies
a partial evaluator for the instructions at which it needs facts. Other
computations use Flow's existing symbolic register semantics. Only the
intervening lengths, residual calls and live outputs cross the boundary.
-/

namespace Lachesis.Project

open Flow

/-- The gap before a call counts exactly the intervening silent steps. -/
inductive Word (A : Type)
  | done (gap : Nat)
  | call (gap : Nat) (label : A) (rest : Word A)
  deriving DecidableEq, Repr

variable {L A : Type}

namespace Word

def step : Option A → Word A → Word A
  | some a, w => .call 0 a w
  | none, .done n => .done (n+1)
  | none, .call n a w => .call (n+1) a w

def All (P : A → Prop) : Word A → Prop
  | .done _ => True
  | .call _ a w => P a ∧ All P w

def expand (q : Law L) (f : A → Law L) : Word A → List (Law L)
  | .done n => List.replicate n q
  | .call n a w => List.replicate n q ++ f a :: expand q f w

theorem expand_step (w : Word A) (a : Option A) (q : Law L) (f : A → Law L) :
    (w.step a).expand q f = a.elim q f :: w.expand q f := by
  cases a <;> cases w <;> simp [step,expand,List.replicate_succ]

theorem all_step (w : Word A) (a : Option A) (P : A → Prop) :
    (w.step a).All P ↔ (∀ z ∈ a, P z) ∧ w.All P := by
  cases a <;> cases w <;> simp [step,All]

end Word

/-- An unambiguous set of conditions on just the named registers.
If a register occurs twice both conditions must hold. -/
abbrev Fields := List (Nat × Value)

def FitsFields (ρ : Valuation) (xs : Fields) (s : State) : Prop :=
  ∀ d v, (d,v) ∈ xs → ∃ n, s.regs d = some n ∧ Fits ρ v n

def initial : Fields → Bank
  | [] => ∅
  | (d,v) :: xs => (initial xs).insert d v

def retain (b : Bank) (ds : List Nat) : Option Fields :=
  ds.mapM fun d => b[d]?.map (d, ·)

variable {e : Env Nat L} {b : Bank} {s : State} {ρ : Valuation} {xs : Fields}

theorem FitsFields.holds (h : FitsFields ρ xs s) : Holds ρ (initial xs) s := by
  induction xs with
  | nil => intro d v hv; simp [initial] at hv
  | cons x xs ih =>
    obtain ⟨d,v⟩ := x
    intro p z hp
    simp only [initial, Std.TreeMap.getElem?_insert, Std.compare_eq_iff_eq] at hp
    split at hp
    · rename_i he
      cases he
      cases hp
      exact h _ _ (.head _)
    · exact ih (fun _ _ hu => h _ _ (.tail _ hu)) hp

theorem retain_ok {ds : List Nat} (h : Holds ρ b s) (hr : retain b ds = some xs) :
    FitsFields ρ xs s := by
  unfold retain at hr
  induction ds generalizing xs with
  | nil =>
    cases hr
    intro _ _ hm
    cases hm
  | cons d ds ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff,
      Option.pure_def, Option.some.injEq] at hr
    obtain ⟨_,⟨v,hv,rfl⟩,ys,hy,rfl⟩ := hr
    intro p z hp
    rcases List.mem_cons.mp hp with he | hm
    · cases he
      exact h hv
    · exact ih hy _ _ hm

/-- A register interface before a cut. -/
def At (ρ : Valuation) (pc : Nat) (xs : Fields) (s : State) : Prop :=
  s.pc = pc ∧ s.fault = false ∧ FitsFields ρ xs s

structure Move (A : Type) where
  pc : Nat
  bank : Bank
  call : Option A

structure Config (A : Type) where
  window : Nat
  reduce : Term → Term := id
  emit : Nat → Instr Nat → Bank → Option (A × Bank)
  stop : Nat → Nat → Bool

def advance (cfg : Config A) (pc : Nat) (b : Bank) (line : Line) : Option (Move A) := do
  if !(← branch b line.1) then return ⟨pc+1,b,none⟩
  if let some (p,u) := silent cfg.reduce cfg.window pc b line.2 then return ⟨p,u,none⟩
  let (a,u) ← cfg.emit pc line.2 b
  return ⟨pc+1,u,some a⟩

/-- The residual program, its next control point and just the live registers there. -/
structure Result (A : Type) where
  w : Word A
  pc : Nat
  fields : Fields
  deriving DecidableEq, Repr

def scan (cfg : Config A) (code : Array Line) (out : List Nat) :
    Nat → Nat → Bank → Option (Result A)
  | fuel, pc, b => do
    if cfg.stop fuel pc then return ⟨.done 0,pc,← retain b out⟩
    let k+1 := fuel | none
    let m ← advance cfg pc b (← code[pc]?)
    let r ← scan cfg code out k m.pc m.bank
    return { r with w := r.w.step m.call }

variable {cfg : Config A} {P : A → Prop} {f : A → Law L}

/-- An instruction handler is independent of the control-flow proof.
Only the residual calls on the path are required to satisfy P. -/
def Correct (cfg : Config A) (e : Env Nat L) (ρ : Valuation) (P : A → Prop) (f : A → Law L) : Prop :=
  ∀ ⦃s : State⦄ ⦃g i b a u⦄, e.code[s.pc]? = some (g,i) → g.eval e s = some true →
    s.fault = false → Holds ρ b s → cfg.emit s.pc i b = some (a,u) → P a →
    (f a).thenDo e (fun z => z.pc = s.pc+1 ∧ z.fault = false ∧ Holds ρ u z) s

theorem advance_ok {g i} {m : Move A}
    (hw : cfg.window = e.window) (hs : Sound ρ cfg.reduce) (correct : Correct cfg e ρ P f)
    (hc : e.code[s.pc]? = some (g,i)) (hf : s.fault = false) (hb : Holds ρ b s)
    (h : advance cfg s.pc b (g,i) = some m) (ok : ∀ a ∈ m.call, P a) :
    (m.call.elim (quiet e) f).thenDo e
      (fun z => z.pc = m.pc ∧ z.fault = false ∧ Holds ρ m.bank z) s := by
  unfold advance at h
  cases hg : branch b g with
  | none => simp [hg] at h
  | some enabled =>
    have he := hb.branch e hg
    cases enabled with
    | false =>
      simp [hg] at h
      subst m
      obtain ⟨can,after⟩ := skip hc he hf
      refine quiet_of_valid ⟨_,_,can⟩ ?_
      intro r z hr
      obtain ⟨rfl,rfl⟩ := after r z hr
      exact ⟨rfl,rfl,hf,hb.adv⟩
    | true =>
      cases h0 : silent cfg.reduce cfg.window s.pc b i with
      | some p =>
        obtain ⟨p,u⟩ := p
        simp [hg,h0] at h
        subst m
        rw [hw] at h0
        obtain ⟨can,after⟩ := silent_ok hs hb h0
        refine quiet_of_valid (can.valid hc he hf) ?_
        intro r z hr
        obtain ⟨hr,hp,hf',hb'⟩ := after r z (took hc he hf hr)
        exact ⟨hr,hp,hf'.trans hf,hb'⟩
      | none =>
        cases h1 : cfg.emit s.pc i b with
        | none => simp [hg,h0,h1] at h
        | some p =>
          obtain ⟨a,u⟩ := p
          simp [hg,h0,h1] at h
          subst m
          exact correct hc he hf hb h1 (ok a rfl)

theorem sound {out : List Nat} {n : Nat} {z : Result A}
    (hw : cfg.window = e.window) (hs : Sound ρ cfg.reduce) (correct : Correct cfg e ρ P f)
    (hf : s.fault = false) (hb : Holds ρ b s)
    (h : scan cfg e.code.toArray out n s.pc b = some z) (ok : z.w.All P) :
    chain e (z.w.expand (quiet e) f) (At ρ z.pc z.fields) s := by
  induction n generalizing s b z with
  | zero =>
    by_cases stop : cfg.stop 0 s.pc
    · simp [scan,stop, Option.bind_eq_some_iff] at h
      obtain ⟨ys,hy,rfl⟩ := h
      exact ⟨rfl,hf,retain_ok hb hy⟩
    · simp [scan,stop] at h
  | succ n ih =>
    by_cases stop : cfg.stop (n+1) s.pc
    · simp [scan,stop, Option.bind_eq_some_iff] at h
      obtain ⟨ys,hy,rfl⟩ := h
      exact ⟨rfl,hf,retain_ok hb hy⟩
    · rw [scan] at h
      simp only [stop, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff,
        List.getElem?_toArray, Option.pure_def, Option.some.injEq] at h
      obtain ⟨⟨g,i⟩,hc,m,hm,u,hu,rfl⟩ := h
      change (u.w.step m.call).All P at ok
      obtain ⟨first,rest⟩ := Word.all_step .. |>.mp ok
      have next := advance_ok hw hs correct hc hf hb hm first
      simp only [Word.expand_step,chain_cons]
      apply next.mono
      rintro v ⟨hp,hf',hb'⟩
      exact ih hf' hb' (by rwa [hp]) rest

theorem derive {out : List Nat} {n pc : Nat} {z : Result A}
    (hw : cfg.window = e.window) (hs : Sound ρ cfg.reduce) (correct : Correct cfg e ρ P f)
    (h : scan cfg e.code.toArray out n pc (initial xs) = some z) (ok : z.w.All P)
    (hi : At ρ pc xs s) :
    chain e (z.w.expand (quiet e) f) (At ρ z.pc z.fields) s := by
  obtain ⟨hp,hf,hb⟩ := hi
  exact sound hw hs correct hf hb.holds (by rwa [hp]) ok

end Lachesis.Project
