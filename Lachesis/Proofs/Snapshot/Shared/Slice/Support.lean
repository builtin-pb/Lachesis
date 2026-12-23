import Proofs.Kit.Flow.Terms

/-!
# Checking properties of expressions on bounded variables

A query pays only for the distinct variables in its expressions.
Repeated uses share the valuation, including across different operands.
No bound on steps or loop visits enters this check.
-/

namespace Lachesis.Flow

def Term.vars : Term → List Nat
  | .lit _ => []
  | .var i => [i]
  | .unary _ x | .disp x .. | .part x .. => x.vars
  | .binary _ x y => x.vars ++ y.vars
  | .ternary _ x y z => x.vars ++ y.vars ++ z.vars

theorem Term.agree {ρ ν : Valuation} {t : Term}
    (h : ∀ i ∈ t.vars, ρ i = ν i) : t.eval ρ = t.eval ν := by
  induction t with
  | lit => rfl
  | var i => exact h i List.mem_cons_self
  | unary _ _ ih | disp _ _ _ ih | part _ _ _ ih => simp only [eval, ih h]
  | binary _ _ _ ih ih' =>
    rw [vars] at h
    exact congrArg₂ (fun x y => AluOp.apply _ [x,y])
      (ih fun i m => h i (List.mem_append_left _ m))
      (ih' fun i m => h i (List.mem_append_right _ m))
  | ternary _ _ _ _ hx hy hz =>
    simp only [vars,List.mem_append] at h
    rw [eval,eval,hx (fun i m => h i (.inl (.inl m))),hy (fun i m => h i (.inl (.inr m))),
      hz (fun i m => h i (.inr m))]

end Lachesis.Flow

namespace Lachesis.Slice

open Flow

def Bounded (cap ρ : Valuation) := ∀ i, ρ i < cap i

def put (ρ : Valuation) (i n : Nat) : Valuation := fun k => if k = i then n else ρ k

def every (cap : Valuation) : List Nat → (Valuation → Bool) → Bool
  | [], f => f (fun _ => 0)
  | i :: is, f => (List.range (cap i)).all fun n => every cap is (fun ν => f (put ν i n))

variable {cap ρ : Valuation}

theorem every.witness {is : List Nat} {f : Valuation → Bool}
    (h : every cap is f) (b : Bounded cap ρ) :
    ∃ ν, f ν ∧ ∀ i ∈ is, ν i = ρ i := by
  induction is generalizing f with
  | nil => exact ⟨_,h,by simp⟩
  | cons i is ih =>
    rw [every,List.all_eq_true] at h
    obtain ⟨ν,hν,eq⟩ := ih (h (ρ i) (List.mem_range.mpr (b i)))
    refine ⟨_,hν,?_⟩
    intro k m
    by_cases e : k = i
    · simp [put,e]
    · simp [put,e,eq k ((List.mem_cons.mp m).resolve_left e)]

def test (cap : Valuation) (ts : List Term) (f : List Nat → Bool) : Bool :=
  every cap (ts.flatMap Term.vars).eraseDups (fun ν => f (ts.map (Term.eval ν)))

theorem test.holds {ts : List Term} {f : List Nat → Bool}
    (h : test cap ts f) (b : Bounded cap ρ) : f (ts.map (Term.eval ρ)) := by
  obtain ⟨ν,hν,eq⟩ := every.witness h b
  have same : ts.map (Term.eval ν) = ts.map (Term.eval ρ) := by
    refine List.map_congr_left fun t m => Term.agree fun i mi => ?_
    exact eq i (List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨t,m,mi⟩))
  rwa [← same]

end Lachesis.Slice
