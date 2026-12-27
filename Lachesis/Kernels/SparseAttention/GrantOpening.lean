import Kernels.SparseAttention.GrantTransfer

/-! # The only action returning cells is after all the barriers -/

namespace Lachesis.SparseAttention.Grant.Checks
open Front

variable {k : KLaunch} {t : Thread k} {q : Tree} {n pc : Nat}

private theorem alloc (more : Checks t.1 n .clean q) :
    Checks t.1 n .clean (Tree.alloc t pc q) := by
  refine idle (fun h => (h rfl).elim) ?_ (fun _ _ => more)
  rintro _ _ _ _ ⟨rfl,_⟩
  simp only [Tree.meetRecord,↓reduceIte]
  split
  · unfold Tree.allocTail
    split <;> refine ⟨?_,?_,?_⟩
    all_goals first
      | (rintro _ ⟨l,h⟩; rcases l with _|_|l <;> cases h)
      | (rintro ⟨_,_,h⟩; cases h)
      | (intro _ _ h; cases h.1)
  · exact .short rfl (by rintro _ ⟨l,h⟩; cases l <;> cases h)

private theorem reserve (more : Checks t.1 n .clean q) :
    Checks t.1 n .clean (Tree.reserve t q) := by
  refine alloc (meeting fun _ _ => read fun _ _ => idle (fun h => (h rfl).elim)
    ?_ (fun _ _ => more))
  rintro _ _ _ _ rfl
  simp only [Tree.meetRecord,↓reduceIte]
  split
  · split
    · refine ⟨?_,?_,?_⟩
      · rintro _ ⟨l,h⟩; rcases l with _|_|l <;> cases h
      · rintro ⟨_,_,h⟩; cases h
      · intro _ _ h; cases h.1
    · exact .short rfl (by rintro _ ⟨l,h⟩; rcases l with _|_|l <;> cases h)
  · exact .short rfl (by rintro _ ⟨l,h⟩; cases l <;> cases h)

private theorem publish {ws : List (Nat × MbCount)} (more : Checks t.1 n .clean q) :
    Checks t.1 n .clean (Tree.publish t pc ws q) := by
  apply elect
  split
  · induction ws with
    | nil => exact fence more
    | cons w ws ih =>
      exact record (fun h => (h rfl).elim)
        (fun _ => .short rfl (by rintro _ ⟨l,h⟩; cases l <;> cases h)) ih
  · exact more

theorem prologue (more : Checks t.1 n .clean q) :
    Checks t.1 n .clean (Tree.prologue t q) := by
  refine meeting fun _ _ => meeting fun _ _ => ?_
  unfold Tree.prepare
  split
  · exact reserve (other (by decide) more)
  split
  · exact publish (other (by decide) more)
  split
  · exact publish (other (by decide) more)
  · exact other (by decide) more

variable {c : Nat}

theorem drain (more : Checks c n .clean q) : Checks c n .clean (Tree.drain q) :=
  record (fun h => (h rfl).elim)
    (fun _ => .short rfl (by rintro _ ⟨l,h⟩; cases l <;> cases h)) more

private theorem exit : Checks c 0 .clean Tree.exit :=
  record (fun h => (h rfl).elim)
    (fun _ => .short rfl (by rintro _ ⟨l,h⟩; cases l <;> cases h)) .done

theorem softExit : Checks t.1 0 .clean (Tree.softExit t) := by
  refine drain ?_
  split
  · refine .step (fun _ => rfl) ?_ (fun _ _ => exit)
    rintro _ _ _ _ rfl
    refine ⟨?_,fun _ => rfl,?_,fun _ _ => rfl,fun _ _ _ => .inl rfl,
      fun _ h e => (h e).elim⟩
    · rintro _ ⟨l,h⟩
      unfold Tree.meetRecord at h
      split at h <;> rcases l with _|_|l <;> cases h
    · intro _ _ h
      have he := h.1
      simp only [Tree.meetRecord,↓reduceIte] at he
      split_ifs at he <;> cases he
  · exact exit

end Lachesis.SparseAttention.Grant.Checks
#print axioms Lachesis.SparseAttention.Grant.Checks.prologue
