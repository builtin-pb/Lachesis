import Proofs.Snapshot.Shared.Slice.Support
import Proofs.Snapshot.Shared.Slice.Index
import Proofs.Snapshot.Shared.Project.Calculate

/-!
# One sparse invariant for a whole thread

The table describes register values on entry to individual instructions.
Each register has one expression, but it need only be correct when live.
Variable zero is the rank contributing the shared window, variable one
the thread index. Other variables can be rebound, subject to a frame
check on every expression surviving that instruction.
-/

namespace Lachesis.Slice

open Flow Project

structure Table where
  forms : Index Term
  uses : Index (List Nat)
  limits : Index (List (Nat × Nat)) := .empty

/-- Point-specific refinements of the global bounds. For example, a
freshly cleared cursor can seed counters of smaller periods until
it is first advanced. -/
def Table.extra (b : Table) (pc : Nat) := b.limits.get pc []

def Table.restrict (b : Table) (cap : Valuation) (pc : Nat) : Valuation :=
  fun k => ((b.extra pc).lookup k).getD (cap k)

def Local (b : Table) (pc : Nat) (ρ : Valuation) :=
  ∀ c ∈ b.extra pc, ρ c.1 < c.2

def Table.passes (b : Table) (pc q : Nat) :=
  (b.extra q).all fun c => (b.extra pc).contains c

def Table.live (b : Table) (pc : Nat) : List Nat := b.uses.get pc []

def Table.form (b : Table) (d : Nat) : Term := b.forms.get d (.lit 0)

def window (r : Term) : Term := .binary (.mulLo 64) r (.lit PTX.ctaSharedWindow)

def Table.src (b : Table) : Src Nat → Term
  | .reg d => b.form d
  | .imm n => .lit n
  | .shared n => .binary (.add 64) (window (.var 0)) (.lit n)
  | .disp d w k => .disp (b.form d) w k

def Table.available (b : Table) (pc : Nat) : Src Nat → Bool
  | .shared n => n < 2^32
  | a => a.reg?.all (b.live pc).contains

variable {L : Type} {b : Table} {e : Env Nat L} {s : State} {cap ρ : Valuation}

structure Fixed (e : Env Nat L) (cap ρ : Valuation) : Prop where
  bounded : Bounded cap ρ
  localBase : ρ 0 * PTX.ctaSharedWindow = e.window
  thread : ρ 1 = e.tid

def Holds (b : Table) (s : State) (ρ : Valuation) : Prop :=
  ∀ d ∈ b.live s.pc, s.regs d = some ((b.form d).eval ρ)

def Sat (b : Table) (e : Env Nat L) (cap : Valuation) (s : State) : Prop :=
  ∃ ρ, Fixed e cap ρ ∧ Local b s.pc ρ ∧ Holds b s ρ

theorem Local.bounded {p : Nat} (a : Local b p ρ) (f : Bounded cap ρ) :
    Bounded (b.restrict cap p) ρ := by
  intro k
  unfold Table.restrict
  cases h : (b.extra p).lookup k with
  | none => exact f k
  | some n => exact a (k,n) (by obtain ⟨_,_,he,_⟩ := List.lookup_eq_some_iff.mp h; rw [he]; simp)

theorem Local.pass {p q : Nat} (a : Local b p ρ) (h : b.passes p q) : Local b q ρ := by
  intro c m
  exact a c (by simpa using List.all_eq_true.mp h c m)

structure Layout (e : Env Nat L) (cap : Valuation) : Prop where
  small : e.window < 2^56
  route : e.mapa = Front.mapaOf (cap 0)

theorem Holds.read {a : Src Nat} (h : Holds b s ρ) (fix : Fixed e cap ρ) (cfg : Layout e cap)
    (use : b.available s.pc a) : s.val e a = some ((b.src a).eval ρ) := by
  cases a with
  | imm => rfl
  | reg d => exact h d (by simpa [Table.available, Src.reg?] using use)
  | disp d w k =>
    have hd : d ∈ b.live s.pc := by simpa [Table.available, Src.reg?] using use
    simp [Table.src, Term.eval,TState.val,h d hd]
  | shared n =>
    have bound := cfg.small
    have hn : n < 2^32 := by simpa [Table.available] using use
    change some (e.window + n) = some (((ρ 0 * PTX.ctaSharedWindow) % 2^64 + n) % 2^64)
    rw [fix.localBase,Nat.mod_eq_of_lt (show e.window < 2^64 by omega),
      Nat.mod_eq_of_lt (show e.window + n < 2^64 by omega)]

theorem Holds.reads {args : List (Src Nat)} (h : Holds b s ρ) (fix : Fixed e cap ρ) (cfg : Layout e cap)
    (use : args.all (b.available s.pc)) :
    args.mapM (s.val e) = some ((args.map b.src).map (Term.eval ρ)) := by
  induction args with
  | nil => rfl
  | cons a args ih =>
    rw [List.all_cons,Bool.and_eq_true] at use
    simp [h.read fix cfg use.1,ih use.2]

end Lachesis.Slice
