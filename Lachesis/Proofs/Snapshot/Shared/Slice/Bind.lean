import Proofs.Snapshot.Shared.Slice.Produce

/-!
# Closing a back edge by rebinding a variable

A result is either the declared expression or a new value of a
bounded variable. Forgetting its old value is sound precisely when
the other live expressions survive. We check the sufficient condition
that they do not mention that variable.
-/

namespace Lachesis.Slice

open Flow

def Table.permitted (b : Table) (cap : Valuation) (pc k : Nat) : List Nat → Bool
  | [n] => n < cap k && (b.extra (pc+1)).all fun c =>
      if c.1 = k then decide (n < c.2) else (b.extra pc).contains c
  | _ => false

def Table.forget (b : Table) (cap : Valuation) (pc d : Nat) (t : Term) : Bool :=
  match b.form d with
  | .var k => 2 ≤ k && test (b.restrict cap pc) [t] (b.permitted cap pc k) &&
      (b.live (pc+1)).all fun i => i == d || !(b.form i).vars.contains k
  | _ => false

def Table.binds (b : Table) (cap : Valuation) (pc d : Nat) (t : Term) : Bool :=
  (b.live (pc+1)).all (fun i => i == d || (b.live pc).contains i) &&
    ((decide (b.form d = t) && b.passes pc (pc+1)) || b.forget cap pc d t)

variable {L : Type} {b : Table} {e : Env Nat L} {s : State} {cap ρ : Valuation} {d : Nat} {t : Term}

private theorem Fixed.rebind {k n : Nat} (f : Fixed e cap ρ) (hi : 2 ≤ k) (lo : n < cap k) :
    Fixed e cap (put ρ k n) := by
  refine ⟨?_,by simpa [put,show 0 ≠ k by omega] using f.localBase,
    by simpa [put,show 1 ≠ k by omega] using f.thread⟩
  intro i
  by_cases he : i = k
  · simpa [put,he] using lo
  · simpa [put,he] using f.bounded i

theorem Table.binds_ok (h : Holds b s ρ) (fix : Fixed e cap ρ)
    (localIn : Local b s.pc ρ) (ok : b.binds cap s.pc d t) : Sat b e cap (s.set d (t.eval ρ)).adv := by
  obtain ⟨carried,assign⟩ := Bool.and_eq_true_iff.mp ok
  suffices ∃ ν, Fixed e cap ν ∧ Local b (s.pc+1) ν ∧ (b.form d).eval ν = t.eval ρ ∧
      ∀ i ∈ b.live (s.pc+1), i ≠ d → (b.form i).eval ν = (b.form i).eval ρ by
    obtain ⟨ν,f,a,val,rest⟩ := this
    refine ⟨ν,f,a,?_⟩
    intro i m
    change i ∈ b.live (s.pc+1) at m
    by_cases he : i = d
    · simp [TState.adv,TState.set,he,val]
    · have live := List.all_eq_true.mp carried _ m
      have prev : i ∈ b.live s.pc := by simpa [he] using live
      simp [TState.adv,TState.set,he,h i prev,rest i m he]
  rcases Bool.or_eq_true_iff.mp assign with eq | rebind
  · obtain ⟨same,pass⟩ := Bool.and_eq_true_iff.mp eq
    exact ⟨ρ,fix,localIn.pass pass,by rw [of_decide_eq_true same],fun _ _ _ => rfl⟩
  unfold Table.forget at rebind
  cases hd : b.form d <;> rw [hd] at rebind <;> try contradiction
  case var k =>
    simp only [Bool.and_eq_true] at rebind
    obtain ⟨⟨hi,lo⟩,free⟩ := rebind
    have good := test.holds lo (localIn.bounded fix.bounded)
    simp only [List.map_cons,List.map_nil,permitted,Bool.and_eq_true,decide_eq_true_eq] at good
    refine ⟨_,fix.rebind (of_decide_eq_true hi) good.1,?_,by simp [Term.eval,put],?_⟩
    · intro c mem
      have allow := List.all_eq_true.mp good.2 c mem
      by_cases he : c.1 = k
      · simpa [put,he] using allow
      · simpa [put,he] using localIn c (by simpa [he] using allow)
    intro i m ne
    have absent : k ∉ (b.form i).vars := by simpa [ne] using List.all_eq_true.mp free _ m
    exact Term.agree fun j hj => ite_eq_right (show j ≠ k from fun h => absent (h ▸ hj))

end Lachesis.Slice
