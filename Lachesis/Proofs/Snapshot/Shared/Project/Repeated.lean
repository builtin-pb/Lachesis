import Proofs.Snapshot.Shared.Project.Offer

/-!
# A warp can stop in any repetition of the common word

The final visit number is local to a lane. Sites in shorter prefixes
determine the same offers as the corresponding sites on longer paths.
-/
namespace Lachesis.Project.Trace
open Flow Warp

variable {L : Type} {e : Env Nat L} {rs : List (StepOut L)}
  {x : Trace e rs} {a b c i j k m n p q : Nat} {w : List Nat}

def blocks (w : List Nat) (n : Nat) := (List.replicate n w).flatten

theorem blocks.le {n m : Nat} (le : n ≤ m) :
    blocks w n <+: blocks w m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  exact ⟨blocks w k,by rw [blocks,blocks,blocks,List.replicate_add,List.flatten_append]⟩

theorem blocks.compatible {k l : Nat} (u : (blocks w k)[n]? = some p)
    (r : (blocks w l)[n]? = some q) : p = q := by
  have extend {k j} (z : (blocks w k)[n]? = some j) (le : k ≤ max k l) :
      (blocks w (max k l))[n]? = some j := by
    obtain ⟨t,h⟩ := blocks.le (w := w) le
    rw [← h,List.getElem?_append_left (List.getElem?_eq_some_iff.mp z).choose,z]
  obtain ⟨t,h⟩ := blocks.le (w := w) (le_max_right k l)
  have a := extend u (le_max_left ..)
  rw [← h,List.getElem?_append_left (List.getElem?_eq_some_iff.mp r).choose,r] at a
  exact Option.some.inj a.symm

def repeats (w : List Nat) (n : Nat) (o : Offer) :=
  ∃ k, (blocks w k)[n]? = some o.site

theorem repeats_iff (site : (blocks w k)[n]? = some p) (o : Offer) :
    repeats w n o ↔ o.site = p := by
  constructor
  · rintro ⟨j,h⟩
    exact blocks.compatible h site
  exact fun eq => ⟨_,eq.symm ▸ site⟩

theorem Score.repeated [DecidableEq L] {c : Nat}
    (score : x.Score a b (blocks w k)) (f : Frontier x a p m c) (last : rs.length ≤ b)
    (simple : ∀ ⦃i⦄, a ≤ i → i < rs.length → (x.st i).fault = false →
      (x.st i).pc ∈ w → ∃ o, e.code[(x.st i).pc]? = some (none,o) ∧
        simpleMeeting o ∧ checkedI o = false ∧ Ready e (x.st i)) :
    x.Predicts m (repeats w) := by
  apply score.predicts f (fun lt => (lt.not_ge last).elim)
  intro i n ge lt clean _ _ label
  have mem : (x.st i).pc ∈ w := by
    obtain ⟨z,zs,yes⟩ := List.mem_flatten.mp (List.mem_of_getElem? label)
    rw [(List.mem_replicate.mp zs).2] at yes
    exact yes
  obtain ⟨o,atI,s,free,ready⟩ := simple ge lt clean mem
  refine responds lt rfl atI s ready (fun y _ => (repeats_iff label _).mpr rfl) ?_
  exact fun msg h => ⟨(repeats_iff label _).mp h,by rw [free]; intro; contradiction⟩

end Lachesis.Project.Trace
