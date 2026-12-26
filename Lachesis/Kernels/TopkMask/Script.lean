import Kernels.TopkMask.Walk

/-! # A thread's list of actions

The input to the list is an arbitrary sequence of the model's replies
and choices. A thread stopped part way has followed a prefix of such
a list. The rest of the list need never be executed. In particular
nothing here asserts that arbitrary future replies are admissible. -/

namespace Lachesis.TopkMask
open Flow

abbrev Replies := Nat → Told × Pick
abbrev Script (L A : Type) := Nat → Replies → List (A × StepOut L)

namespace Script
variable {L A : Type} {e : Env Nat L} {bad : StepOut L → Prop}
    {q q' : Script L A} {m m' : Nat} {r : StepOut L} {a : A}

def finish : Script L A := fun _ _ => []

/-- One record at a fixed site; the continuation may depend on its
values. Replies for the rest of the list are independent. -/
def ask (a : A) (next : Nat → Told → Pick → StepOut L × Nat × Script L A) :
    Script L A := fun m o =>
  let (r, m', q') := next m (o 0).1 (o 0).2
  (a, r) :: q' m' (fun i => o (i+1))

def put (a : A) (r : StepOut L) (q : Script L A) : Script L A :=
  fun m o => (a, r) :: q m o

/-- The continuation owns the suffix. What precedes it can supply
the same suffix after a single record, for all its future replies. -/
def plan (e : Env Nat L) (bad : StepOut L → Prop) : Plan L (Script L A) (Option A) where
  does m q r tag n u := match tag with
    | none => r = ⟨[], []⟩ ∧ m = n ∧ q = u
    | some a => ∀ o, ∃ o', q m o' = (a, r) :: u n o
  ends q s := Exited e s ∧ ∀ m o, q m o = []
  stops _ _ r _ := bad r
  idle := none
  idles _ _ := ⟨rfl, rfl, rfl⟩

theorem asked {next : Nat → Told → Pick → StepOut L × Nat × Script L A}
    (t : Told) (p : Pick) (h : next m t p = (r, m', q')) :
    (plan e bad).does m (ask a next) r (some a) m' q' := by
  intro o
  refine ⟨fun i => Nat.casesOn i (t,p) o, ?_⟩
  change (let (r, n, k) := next m t p; (a,r) :: k n o) = _
  rw [h]

theorem puts : (plan e bad).does m (put a r q) r (some a) m q :=
  fun o => ⟨o, rfl⟩

/-- The records not marked by the plan are empty instructions. -/
inductive Align : List (StepOut L) → List (A × StepOut L) → Prop
  | nil : Align [] []
  | silent {rs acts} : Align rs acts → Align (⟨[], []⟩ :: rs) acts
  | issue {rs acts} (a : A) (r : StepOut L) : Align rs acts → Align (r :: rs) ((a,r) :: acts)

theorem extend_path {rs ts} (path : (plan (A := A) e bad).Path m q rs ts m' q') (o : Replies) :
    ∃ acts o', Align rs acts ∧ q m o' = acts ++ q' m' o := by
  induction path with
  | nil => exact ⟨[], o, .nil, rfl⟩
  | skip h _ _ => exact False.elim h
  | @does m q r tg n u rs ts m' q' h _ ih =>
    obtain ⟨acts, w, al, he⟩ := ih
    cases tg with
    | none =>
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨acts, w, .silent al, he⟩
    | some a =>
      obtain ⟨w', hw⟩ := h w
      exact ⟨(a,r) :: acts, w', .issue a r al, by rw [hw, he]; rfl⟩

/-- Recover the instruction numbers of the actions. All other
instructions are silent, and the order is precisely the list order. -/
theorem Align.positions {rs : List (StepOut L)} {acts : List (A × StepOut L)}
    (h : Align rs acts) :
    ∃ f : Nat → Nat, StrictMono f ∧
      (∀ j a r, acts[j]? = some (a,r) → rs[f j]? = some r) ∧
      ∀ i r, rs[i]? = some r → r ≠ ⟨[], []⟩ → ∃ j a, acts[j]? = some (a,r) ∧ f j = i := by
  induction h with
  | nil =>
    exact ⟨id, strictMono_id, by simp, by simp⟩
  | silent _ ih =>
    obtain ⟨f, mono, get, inv⟩ := ih
    refine ⟨fun j => f j + 1, fun i j lt => Nat.succ_lt_succ (mono lt), get, ?_⟩
    rintro (_|i) r hi hr
    · exact (hr (Option.some.inj hi).symm).elim
    obtain ⟨j, a, hj, rfl⟩ := inv i r hi hr
    exact ⟨j, a, hj, rfl⟩
  | issue a x _ ih =>
    obtain ⟨f, mono, get, inv⟩ := ih
    let g : Nat → Nat := fun i => Nat.casesOn i 0 (fun j => f j + 1)
    refine ⟨g, ?_, ?_, ?_⟩
    · rintro (_|i) (_|j) hi
      · exact False.elim (lt_irrefl _ hi)
      · exact Nat.succ_pos _
      · omega
      · exact Nat.succ_lt_succ (mono (Nat.lt_of_succ_lt_succ hi))
    · rintro (_|j) b r h
      · cases h; rfl
      · exact get _ _ _ h
    · rintro (_|i) r hi hr
      · cases hi; exact ⟨0, a, rfl, rfl⟩
      obtain ⟨j, a, hj, rfl⟩ := inv i r hi hr
      exact ⟨j+1, a, hj, rfl⟩

end Script
end Lachesis.TopkMask
#print axioms Lachesis.TopkMask.Script.extend_path
