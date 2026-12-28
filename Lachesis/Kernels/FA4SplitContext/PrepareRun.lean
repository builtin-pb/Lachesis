import Kernels.FA4SplitContext.PrepareChosen

/-! # What follows from the scheduler's three memory responses

The two prefix words suffice through the second CTA barrier. Also
justifying the shared sum gives every store of every completed lane.
An incomplete lane cannot have a later event past an unresolved cut. -/

namespace Lachesis.FA4SplitContext.Prepare
open Front Flow

variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {m n i j : Nat} {x : Entry (Option Nat × Loc)} {z : State}
  {r : StepOut (Option Nat × Loc)}

theorem Script.count {es} (q : Script H t n m es) : m + meetings es = n := by
  induction q with
  | nil => rfl
  | step _ _ ih => simpa [meetings,Nat.add_assoc] using ih

theorem early (H : History c S p f a) : Inputs H 2 :=
  ⟨fun h => by omega, fun h => by omega, fun h => by omega⟩

theorem past (F : Frame H) (P : Path H t z) (ht : t.1.val = 0)
    (inputs : Inputs H m) (later : P.pre.length < i)
    {e : H.E} {k y} (ev : H.X.ev e = .own t (t,i) k y) : m < meetings P.done := by
  obtain ⟨_,_,eq,at_⟩ := H.own ev
  cases eq
  obtain ⟨r,hr,_⟩ := Option.bind_eq_some_iff.mp at_
  obtain ⟨x,q,role,hq,shape,bad⟩ := head_cut P ht later.le hr
  by_contra! low
  exact bad (role.answer ht F (inputs.mono low) (selected F (inputs.mono low)) hq shape
    (H.visible_before ev later hq))

theorem clear (F : Frame H) (P : Path H t z) (ht : t.1.val = 0)
    (inputs : Inputs H 11) (present : H.Present t) : P.post = [] := by
  by_contra h
  obtain ⟨x,r,hx,hr,shape,bad⟩ := P.cut h
  rw [show (S.prog.env t).start.meets = 0 from rfl,Nat.zero_add] at shape
  have total := (plan H ht).count
  rw [P.script_eq,meetings,List.map_append,List.sum_append] at total
  have low : meetings P.done ≤ 11 := by unfold meetings; omega
  have ready := inputs.mono low
  exact bad ((cut_role P ht hx).answer ht F ready (selected F ready) hr shape
    (History.Present.visible H present hr))

theorem issued (F : Frame H) (P : Path H t z) (ht : t.1.val = 0)
    (inputs : Inputs H 11) (present : H.Present t) :
    (H.runs t).length ≤ 118 ∧ Run (S.prog.env t) (S.prog.env t).start (H.runs t) z ∧
    ((∃ r y, Valid (S.prog.env t) z r y) ∨ P.todo = [] ∧ Exited (S.prog.env t) z) := by
  have done := clear F P ht inputs present
  simp only [P.steps_eq,done,List.append_nil]
  refine ⟨P.limit,?_⟩
  rcases P.last with ⟨_,hr,h⟩ | ⟨_,_,_,_,_,_,eq,_⟩
  · exact ⟨hr,h⟩
  rw [done] at eq
  contradiction

theorem complete (F : Frame H) (ht : t.1.val = 0) (inputs : Inputs H 11)
    (present : H.Present t)
    (run : Run (S.prog.env t) (S.prog.env t).start (H.runs t) z)
    (exit : Exited (S.prog.env t) z) : Nonempty (Along 0 (trace t c p) (H.runs t)) := by
  obtain ⟨P⟩ := segment (sim H ht) run.issues
  have eq := clear F P ht inputs present
  rcases (issued F P ht inputs present).2.2 with ⟨r,y,v⟩|⟨done,_⟩
  · exact (Exited.stuck exit r y v).elim
  simp only [P.script_eq,done,List.append_nil,P.steps_eq,eq,List.append_nil]
  exact ⟨P.along⟩

end Lachesis.FA4SplitContext.Prepare
