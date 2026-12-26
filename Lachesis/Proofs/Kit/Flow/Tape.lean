import Proofs.Kit.Flow.Program
import Proofs.Kit.Sync

/-!
# States of a run, indexed like its records

The state at the first visit to a PC in an interval fixes the choice at an unresolved branch. Since a straight path is increasing in PC, each of its choices is made on the first such visit. This lets a path checker verify both directions of a branch independently of its data.
-/

namespace Lachesis.Flow

variable {L : Type} {e : Env Nat L} {rs : List (StepOut L)} {s : State}

structure Tape (e : Env Nat L) (rs : List (StepOut L)) where
  st : Nat → State
  start : st 0 = e.start
  prior : ∀ ⦃i⦄, i ≤ rs.length → Run e e.start (rs.take i) (st i)
  step : ∀ ⦃i r⦄, rs[i]? = some r → Valid e (st i) r (st (i+1))

private theorem states {a : State} (h : Run e a rs s) :
    ∃ f : Nat → State, f 0 = a ∧ f rs.length = s ∧
      (∀ ⦃i⦄, i ≤ rs.length → Run e a (rs.take i) (f i)) ∧
      ∀ ⦃i r⦄, rs[i]? = some r → Valid e (f i) r (f (i+1)) := by
  induction rs generalizing a with
  | nil =>
    subst s
    exact ⟨fun _ => a, rfl, rfl, fun _ _ => by simp [Run,RunBy], by simp⟩
  | cons r rs ih =>
    obtain ⟨b,hv,h'⟩ := h
    obtain ⟨f,hf,he,hp,hs⟩ := ih h'
    refine ⟨fun i => match i with | 0 => a | i+1 => f i, rfl, he, ?_, ?_⟩
    · rintro (_ | i) hi
      · rfl
      · rw [List.take_succ_cons]
        exact ⟨b,hv,hp (Nat.le_of_succ_le_succ hi)⟩
    · rintro (_ | i) y hy
      · obtain rfl : r = y := Option.some.inj hy
        change Valid e a r (f 0)
        rwa [hf]
      · exact hs hy

theorem of_run (h : Run e e.start rs s) : ∃ x : Tape e rs, x.st rs.length = s := by
  obtain ⟨f,hf,he,hp,hs⟩ := states h
  exact ⟨⟨f,hf,hp,hs⟩,he⟩

namespace Tape

variable (x : Tape e rs) {base i j pc : Nat}

theorem last_run : Run e e.start rs (x.st rs.length) := by
  simpa using x.prior (Nat.le_refl rs.length)

def First (base i : Nat) : Prop :=
  base ≤ i ∧ ∀ j, base ≤ j → j < i → (x.st j).pc < (x.st i).pc

theorem first (i : Nat) : x.First i i := ⟨le_rfl, by intros; omega⟩

theorem First.next {x : Tape e rs} (h : x.First base i) (he : (x.st i).pc < (x.st (i+1)).pc) :
    x.First base (i+1) := by
  refine ⟨Nat.le.step h.1, ?_⟩
  intro j hj hji
  rcases (Nat.le_of_lt_succ hji).eq_or_lt with rfl | hji
  · exact he
  · exact Nat.lt_trans (h.2 j hj hji) he

theorem First.unique {x : Tape e rs} (h : x.First base i) (h' : x.First base j)
    (he : (x.st i).pc = (x.st j).pc) : i = j := by
  rcases Nat.lt_trichotomy i j with hl | h | hl
  · exact absurd he (Nat.ne_of_lt (h'.2 i h.1 hl))
  · exact h
  · exact absurd he (Nat.ne_of_gt (h.2 j h'.1 hl))

open Classical in
noncomputable def visit (base pc : Nat) : Nat :=
  if h : ∃ i, x.First base i ∧ (x.st i).pc = pc then h.choose else base

theorem visit_eq (h : x.First base i) : x.visit base (x.st i).pc = i := by
  have hx : ∃ j, x.First base j ∧ (x.st j).pc = (x.st i).pc := ⟨i,h,rfl⟩
  rw [visit, dite_eq_left hx]
  exact hx.choose_spec.1.unique h hx.choose_spec.2

noncomputable def choice (base pc : Nat) : Bool :=
  ((e.code[pc]?).bind fun l => l.1.eval e (x.st (x.visit base pc))).getD false

theorem directed {cfg : Config} (h : x.First base i)
    (hc : ∀ pc a, cfg.choose pc = some a → a = x.choice base pc) : Directed e (x.st i) cfg := by
  intro a ha g z hcode hd
  rw [hc _ _ ha, choice, hcode, Option.bind_some, x.visit_eq h]
  cases he : g.eval e (x.st i)
  · contradiction
  · rfl

end Tape

end Lachesis.Flow
