import Proofs.Snapshot.Shared.Project.Passage

/-!
# Predicting the sites of a warp's meetings

The word lists sites in order, with repetitions. Lanes independently
locate the slots of this word along their actual paths. A prediction
needs regular advancement only at *earlier* steps, so it applies to
the offer made by a first failing step too.
-/
namespace Lachesis.Project.Trace
open Flow Warp

variable {L : Type} {e : Env Nat L} {rs : List (StepOut L)}
  {x : Trace e rs} {a b c i n p : Nat} {w v : List Nat}

/-- One meeting counted on a masked line. A failed meeting may
stay on the same line, so exclude that case from a regular prefix. -/
def meeting (code : List Line) (p : Nat) : Bool := code[p]?.any fun l => l.2.mask.isSome

def Tick (x : Trace e rs) (i : Nat) : Prop :=
  let hit := meeting e.code (x.st i).pc
  (x.st (i+1)).meets = (x.st i).meets + hit.toNat ∧
  (hit → (x.st (i+1)).pc = (x.st i).pc + 1)

def Ticks (x : Trace e rs) (a b : Nat) : Prop :=
  ∀ ⦃i⦄, a ≤ i → i < b → x.Tick i

structure Score (x : Trace e rs) (a b : Nat) (w : List Nat) : Prop where
  le : a ≤ b
  finish : b ≤ rs.length → x.Ticks a b → (x.st b).meets = (x.st a).meets + w.length
  predict : ∀ ⦃i⦄, a ≤ i → i < b → i < rs.length → x.Ticks a i →
    meeting e.code (x.st i).pc →
      ∃ n, (x.st i).meets = (x.st a).meets + n ∧ w[n]? = some (x.st i).pc

namespace Score

theorem refl (x : Trace e rs) (a) : x.Score a a [] :=
  ⟨le_rfl,fun _ _ => rfl,fun _ h lt => (lt.not_ge h).elim⟩

theorem absent (le : a ≤ b) (f : rs.length < a) (w) : x.Score a b w := by
  refine ⟨le,?_,by intros; omega⟩
  intro bound
  omega

theorem join (u : x.Score a b w) (r : x.Score b c v) : x.Score a c (w ++ v) := by
  refine ⟨u.le.trans r.le,?_,?_⟩
  · intro le ok
    rw [r.finish le (fun _ lo hi => ok (u.le.trans lo) hi),
      u.finish (r.le.trans le) (fun _ lo hi => ok lo (hi.trans_le r.le)),List.length_append,Nat.add_assoc]
  intro i lo hi live ok mask
  rcases lt_or_ge i b with lt|ge
  · obtain ⟨n,h,h'⟩ := u.predict lo lt live ok mask
    exact ⟨n,h,by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h').choose,h']⟩
  obtain ⟨n,h,h'⟩ := r.predict ge hi live (fun _ l z => ok (u.le.trans l) z) mask
  rw [u.finish (ge.trans live.le) (fun _ l z => ok l (z.trans_le ge)),Nat.add_assoc] at h
  exact ⟨_,h,by rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,h']⟩

theorem repeatVisits {atStep : Nat → Nat}
    (step : ∀ i < n, x.Score (atStep i) (atStep (i+1)) w) :
    x.Score (atStep 0) (atStep n) (List.replicate n w).flatten := by
  induction n with
  | zero => exact refl _ _
  | succ n ih =>
    rw [List.replicate_succ',List.flatten_append]
    simpa using (ih (fun i lt => step i (by omega))).join (step n (by omega))

theorem skip (le : a ≤ b) (quiet : ∀ i, a ≤ i → i < b → i < rs.length →
    meeting e.code (x.st i).pc = false) : x.Score a b [] := by
  refine ⟨le,?_,fun i lo hi live _ mask => by rw [quiet i lo hi live] at mask; contradiction⟩
  intro live ok
  induction b, le using Nat.le_induction with
  | base => rfl
  | succ b ge ih =>
    have h := (ok ge (Nat.lt_succ_self _)).1
    rw [quiet b ge (by omega) (by omega)] at h
    exact h.trans (ih (fun i l r => quiet i l (by omega)) (by omega)
      (fun i l r => ok l (by omega)))

end Score
end Lachesis.Project.Trace
