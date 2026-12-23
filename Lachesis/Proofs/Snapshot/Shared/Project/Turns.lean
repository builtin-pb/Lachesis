import Proofs.Snapshot.Shared.Project.Replay

/-!
# Assembling pieces of an issued trace

Give each control point its record position. A loop may consume a
different number of records on every visit. A witness can stop in
any piece, even between an issue and the branch on its response.
-/

namespace Lachesis.Project

open Flow

variable {L : Type} {e : Env Nat L} {rs : List (StepOut L)} {b : Nat}

theorem law_ready {w : Script} {a : Law L} (ha : a ∈ laws e w) : a.before = Ready e := by
  unfold laws at ha
  induction w with
  | done n =>
    rw [Word.expand,List.mem_replicate] at ha
    exact ha.2 ▸ rfl
  | call n y w ih =>
    rw [Word.expand,List.mem_append,List.mem_cons,List.mem_replicate] at ha
    rcases ha with ⟨_,rfl⟩ | rfl | h
    · rfl
    · rfl
    exact ih h

namespace Trace

variable (x : Trace e rs)

theorem Replay.vacuous {w : List (Law L)} (h : rs.length < b) : x.Replay b w := by
  intro i a _ lt
  omega

theorem Replay.ready {x : Trace e rs} {w : Script} (h : x.Replay b (laws e w))
    {j : Nat} (lo : b ≤ j) (hi : j < b + (laws e w).length) (hj : j ≤ rs.length) :
    Ready e (x.st j) := by
  have inside : j-b < (laws e w).length := by omega
  have t := (h (List.getElem?_eq_getElem inside) (by omega)).1
  rw [law_ready (List.getElem_mem inside),Nat.add_sub_of_le lo] at t
  exact t

/-- A list of visits ending in a specified branch. If the list
extends beyond the witness its unreached portion has no obligations.
A conditional postcondition is available exactly at the next cut. -/
theorem traverse {pos : Nat → Nat} {rows : Nat → List (Law L)}
    {S : Nat → State → Prop} {tail : Nat → State → Prop}
    {more : Nat → Bool} {n : Nat}
    (walk : ∀ i, pos i ≤ rs.length → S i (x.st (pos i)) →
      x.Replay (pos i) (rows i) ∧ (pos (i+1) ≤ rs.length →
        (if more i then S (i+1) else tail (i+1)) (x.st (pos (i+1)))))
    (asc : StrictMono pos) (start : pos 0 ≤ rs.length → S 0 (x.st (pos 0)))
    (earlier : ∀ i < n, more i) (last : more n = false) :
    (∀ i ≤ n, x.Replay (pos i) (rows i)) ∧
      (pos (n+1) ≤ rs.length → tail (n+1) (x.st (pos (n+1)))) := by
  have atCut (i) (hi : i ≤ n) (le : pos i ≤ rs.length) : S i (x.st (pos i)) := by
    induction i with
    | zero => exact start le
    | succ i ih =>
      have before := (asc (Nat.lt_succ_self i)).le.trans le
      simpa only [earlier i hi,ite_true] using (walk i before (ih (by omega) before)).2 le
  constructor
  · intro i hi
    rcases le_or_gt (pos i) rs.length with le | gt
    · exact (walk i le (atCut i hi le)).1
    · exact Replay.vacuous x gt
  intro done
  have le := (asc (Nat.lt_succ_self n)).le.trans done
  simpa only [last,Bool.false_eq_true,↓reduceIte] using (walk n le (atCut n le_rfl le)).2 done

/-- A terminal instruction discharges both the record and the lack
of any later issued effect. -/
structure Stop (x : Trace e rs) (b : Nat) : Prop where
  enabled : b ≤ rs.length → Ready e (x.st b)
  limit : rs.length ≤ b+1
  last : b < rs.length → rs[b]? = some ⟨[[.exit]],[]⟩ ∧ Exited e (x.st rs.length)

theorem stop (h : b ≤ rs.length →
    e.code[(x.st b).pc]? = some (none,.exit) ∧ (x.st b).fault = false) : x.Stop b := by
  have can (le : b ≤ rs.length) : Ready e (x.st b) :=
    Can.valid (h le).1 rfl (h le).2 ⟨(),_,_,rfl⟩
  have final (lt : b < rs.length) :
      rs[b]? = some ⟨[[.exit]],[]⟩ ∧ Exited e (x.st (b+1)) := by
    have issued := x.step (List.getElem?_eq_getElem lt)
    obtain ⟨⟨⟩,t⟩ := took (h lt.le).1 rfl (h lt.le).2 ((can lt.le).valid issued)
    simp only [Instr.step,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at t
    rw [List.getElem?_eq_getElem lt,← t.1,← t.2]
    simp [Exited]
  have bound : rs.length ≤ b+1 := by
    by_contra! later
    have hx := (final (by omega)).2
    rcases x.step (List.getElem?_eq_getElem later) with v | ⟨no,_⟩
    · unfold Valid at v
      rw [show e.code[(x.st (b+1)).pc]? = none from hx] at v
      contradiction
    exact no.1 hx
  refine ⟨can,bound,?_⟩
  intro active
  have := final active
  rwa [show rs.length = b+1 by omega]

end Trace
end Lachesis.Project
