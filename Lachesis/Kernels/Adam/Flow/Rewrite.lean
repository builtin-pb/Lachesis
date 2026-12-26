import Proofs.Kit.Flow.Program

/-!
# Local rewrites and inductive assertions at control-flow cuts

The checker can replace a computation with a simpler term, provided the two evaluate to the same word at the current cut. To resume at the next cut it suffices to exhibit the live registers with the new variables expressed in the old ones. This allows the same assertion to serve all visits to a loop header.
-/

namespace Lachesis.Flow

abbrev Rules := List (Term × Term)

def Rules.Correct (ρ : Valuation) (rs : Rules) : Prop :=
  ∀ z ∈ rs, z.1.eval ρ = z.2.eval ρ

def substitute (rs : Rules) (t : Term) : Term :=
  match rs with
  | [] => t
  | (x,y) :: rs => if t = x then y else substitute rs t

def simplify (rs : Rules) : Term → Term
  | .unary .mov x => x
  | t => substitute rs t

variable {ρ ρ' : Valuation} {rs : Rules}

theorem Rules.Correct.apply (h : Rules.Correct ρ rs) (t : Term) : (substitute rs t).eval ρ = t.eval ρ := by
  induction rs with
  | nil => rfl
  | cons p rs ih =>
    obtain ⟨x,y⟩ := p
    rw [substitute]
    split
    · subst t
      exact (h _ (.head ..)).symm
    · exact ih fun z hz => h z (.tail _ hz)

theorem Rules.Correct.sound (h : Rules.Correct ρ rs) : Sound ρ (simplify rs) := by
  intro t
  unfold simplify
  split
  · rfl
  · exact h.apply _

def Term.bind (f : Nat → Term) : Term → Term
  | .lit n => .lit n
  | .var n => f n
  | .unary op x => .unary op (x.bind f)
  | .binary op x y => .binary op (x.bind f) (y.bind f)
  | .ternary op x y z => .ternary op (x.bind f) (y.bind f) (z.bind f)
  | .part x lo w => .part (x.bind f) lo w
  | .disp x w k => .disp (x.bind f) w k

def Term.supported (allow : Nat → Bool) : Term → Bool
  | .lit _ => true
  | .var n => allow n
  | .unary _ x | .part x .. | .disp x .. => x.supported allow
  | .binary _ x y => x.supported allow && y.supported allow
  | .ternary _ x y z => x.supported allow && y.supported allow && z.supported allow

theorem Term.eval_bind {f : Nat → Term} {allow : Nat → Bool}
    (he : ∀ i, allow i → (f i).eval ρ = ρ' i) (x : Term) (hx : x.supported allow) :
    (x.bind f).eval ρ = x.eval ρ' := by
  induction x <;> simp only [Term.supported, Bool.and_eq_true] at hx
  case var => exact he _ hx
  all_goals simp_all only [Term.bind, Term.eval]

abbrev Bindings := List (Nat × Value)

def bank {α : Type} : List (Nat × α) → Std.HashMap Nat α
  | [] => ∅
  | (d,v) :: ds => (bank ds).insert d v

theorem bank_get {α : Type} (b : List (Nat × α)) (d : Nat) :
    (bank b)[d]? = b.lookup d := by
  induction b with
  | nil => simp [bank]
  | cons p b ih =>
    obtain ⟨k,v⟩ := p
    have comm : (k == d) = (d == k) := by
      apply Bool.eq_iff_iff.mpr
      rw [beq_iff_eq, beq_iff_eq, eq_comm]
    rw [bank, Std.HashMap.getElem?_insert, ih, List.lookup_cons, comm]
    cases d == k <;> rfl

def realizes (b : Bindings) (f : Nat → Term) (allow : Nat → Bool) (ds : Bindings) : Bool :=
  ds.all fun (d,v) =>
    match v with
    | none => (b.lookup d).isSome
    | some t => t.supported allow && decide ((b.lookup d) = some (some (t.bind f)))

theorem holds_bank {ds : Bindings} {s : State}
    (hh : ∀ z ∈ ds, ∃ n, s.regs z.1 = some n ∧ Fits ρ z.2 n) : Holds ρ (bank ds) s := by
  induction ds with
  | nil => simp [Holds, bank]
  | cons z ds ih =>
    obtain ⟨d,v⟩ := z
    intro d' v' hd
    simp only [bank, Std.HashMap.getElem?_insert, beq_iff_eq] at hd
    split at hd
    · subst d'
      cases hd
      exact hh _ (.head ..)
    · exact ih (fun z hz => hh z (.tail _ hz)) hd

theorem Holds.realizes {s : State} {b : Bindings} {f : Nat → Term} {ds : Bindings}
    {allow : Nat → Bool} (hb : Holds ρ (bank b) s) (he : ∀ i, allow i → (f i).eval ρ = ρ' i)
    (hc : realizes b f allow ds) :
    Holds ρ' (bank ds) s := by
  apply holds_bank
  rintro ⟨d,_|x⟩ hz
  · obtain ⟨_,hv⟩ := Option.isSome_iff_exists.mp
      (show (b.lookup d).isSome from List.all_eq_true.mp hc (d,none) hz)
    obtain ⟨n,hn,_⟩ := hb ((bank_get b d).trans hv)
    exact ⟨n,hn,fits_unknown _ _⟩
  · obtain ⟨hs,hv'⟩ := Bool.and_eq_true_iff.mp
      (show (x.supported allow && decide ((b.lookup d) = some (some (x.bind f)))) from List.all_eq_true.mp hc (d,some x) hz)
    have hv : (b.lookup d) = some (some (x.bind f)) := of_decide_eq_true hv'
    obtain ⟨n,hn,hx⟩ := hb ((bank_get b d).trans hv)
    exact ⟨n,hn,fits_term.mpr ((x.eval_bind he hs).symm.trans (fits_term.mp hx))⟩

end Lachesis.Flow
