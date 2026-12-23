import Proofs.Snapshot.Shared.Project.Effects
import Proofs.Snapshot.Shared.Project.Access

/-!
# Inverting a projected trace

A nonempty record has to come from a call. A predicate over the calls
can discard whole classes of possible origins before indexing by the
record number. A positive lookup still gives the full record law.
-/

namespace Lachesis.Project

open Flow

def positions {A : Type} (select : A → Bool) : Nat → Word A → List Nat
  | _, .done _ => []
  | b, .call n a rest =>
    let ps := positions select (b+n+1) rest
    if select a then (b+n)::ps else ps

variable {L : Type} {e : Env Nat L} {rs : List (StepOut L)} {b i : Nat}
  {x : Trace e rs} {s : State} {w : Script} {r : StepOut L}

theorem Trace.Replay.position (rep : x.Replay b (laws e w))
    (lo : b ≤ i) (hi : i < b+(laws e w).length)
    (hr : rs[i]? = some r) (ne : r ≠ ⟨[],[]⟩)
    {p : Request Nat → Bool}
    (test : ∀ q, q.Record e r (x.st (i+1)) → p q) :
    i ∈ positions p b w := by
  have len := (List.getElem?_eq_some_iff.mp hr).choose
  have quietCase {b : Nat} {w : Script} (rep : x.Replay b (laws e w)) (lo : b ≤ i) {n : Nat} (lt : i < b+n)
      (rest : List (Law L)) (eq : laws e w = List.replicate n (quiet e) ++ rest) : False := by
    have site : (laws e w)[i-b]? = some (quiet e) := by
      rw [eq,List.getElem?_append_left (by simp; omega)]
      simp [show i-b < n by omega]
    have see := (rep site (by omega)).2
    rw [Nat.add_sub_of_le lo] at see
    exact ne (see r hr).1
  clear len
  induction w generalizing b with
  | done n =>
    simp only [laws,Word.expand,List.length_replicate] at hi
    exact False.elim (quietCase rep lo hi [] (by simp [laws,Word.expand]))
  | call n a tail ih =>
    have h : laws e (.call n a tail) = List.replicate n (quiet e) ++ a.law e :: laws e tail := rfl
    by_cases lt : i < b+n
    · exact False.elim (quietCase rep lo lt _ h)
    by_cases here : i = b+n
    · subst i
      have site : (laws e (.call n a tail))[n]? = some (a.law e) := by
        rw [h,List.getElem?_append_right (by simp)]
        simp
      rw [positions,ite_eq_left (test a ((rep.says site) hr).1)]
      exact List.mem_cons_self
    have rest : x.Replay (b+n+1) (laws e tail) := by
      intro j z row live
      have use : (laws e (.call n a tail))[n+(j+1)]? = some z := by
        rw [h,List.getElem?_append_right (by simp)]
        simpa using row
      have hit := rep use (by omega)
      rwa [show b+(n+(j+1)) = b+n+1+j by omega] at hit
    rw [h,List.length_append,List.length_replicate,List.length_cons] at hi
    have mem := ih rest (by omega) (by omega)
    rw [positions]
    split <;> simp [mem]

def Request.changes : Request Nat → Bool
  | .arrive .. | .init .. | .cancel .. => true
  | _ => false

theorem Touch.not_empty {l : L} {w : Bool} (hit : Touch r l w) : r ≠ ⟨[],[]⟩ := by
  rintro rfl
  cases hit <;> contradiction

theorem Touch.changes {l : L} (hit : Touch r l true) (q : Request Nat)
    (step : q.Record e r s) : q.changes := by
  cases q <;> try rfl
  case wait =>
    obtain ⟨_,_,_,_,rfl⟩ := step
    rcases hit with ⟨hs,hb,_,wr⟩ | ⟨hu,_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl | rfl <;> cases List.mem_singleton.mp hb <;> contradiction
    contradiction
  case load =>
    obtain ⟨_,_,_,_,_,rfl,_⟩ := step
    rcases hit with ⟨hs,hb,_,wr⟩ | ⟨hu,_⟩
    · cases List.mem_singleton.mp hs
      cases List.mem_singleton.mp hb
      contradiction
    contradiction
  case fence =>
    cases step
    rcases hit with ⟨hs,hb,_⟩ | ⟨hu,_⟩
    · cases List.mem_singleton.mp hs
      cases List.mem_singleton.mp hb
    contradiction
  all_goals exact False.elim (hit.not_empty step)

end Lachesis.Project
