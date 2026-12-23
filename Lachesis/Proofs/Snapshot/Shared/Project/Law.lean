import Proofs.Kit.Flow.Silent

/-!
# Finite pieces of a thread, observed up to each reply

An instruction offers its operands before there is a next record. Its
record is described before imposing a condition on the reply. Only
continuation consumes that condition. Thus a consumer can inspect the
first unanswered request without assuming the value it will get.

The same laws apply to a stopped thread, to a thread of a hang and to
the records issued past a stuck point. Where we need to exclude crossing
a stuck point, the law includes the existence of a valid step.
-/

namespace Lachesis.Project

open Flow Prog

variable {L : Type} {e : Env Nat L} {s z : State} {r : StepOut L}

abbrev Issued (e : Env Nat L) (s : State) (r : StepOut L) (z : State) : Prop :=
  Valid e s r z ∨ NoStep e s ∧ r = ⟨[],[]⟩ ∧ Past e s z

def Ready (e : Env Nat L) (s : State) : Prop := ∃ r z, Valid e s r z

theorem Ready.valid (h : Ready e s) (issued : Issued e s r z) : Valid e s r z := by
  rcases issued with hv | ⟨hn,_⟩
  · exact hv
  obtain ⟨a,b,h⟩ := h
  exact (hn.2 a b h).elim

/-- The conditions before a step, after it and for its continuation.
The middle condition describes the record even if the reply is wrong. -/
structure Law (L : Type) where
  before : State → Prop
  afterStep : State → StepOut L → State → Prop
  accepts : State → StepOut L → State → Prop := fun _ _ _ => True

variable {T U : State → Prop} {w v : List (Law L)} {a : Law L}

def Law.thenDo (a : Law L) (e : Env Nat L) (T : State → Prop) (s : State) : Prop :=
  a.before s ∧ ∀ r z, Issued e s r z → a.afterStep s r z ∧ (a.accepts s r z → T z)

def chain (e : Env Nat L) (w : List (Law L)) (T : State → Prop) : State → Prop :=
  w.foldr (fun a t => a.thenDo e t) T

@[simp] theorem chain_nil : chain e [] T = T := rfl
theorem chain_cons : chain e (a :: w) T = a.thenDo e (chain e w T) := rfl

theorem Law.thenDo.mono (h : a.thenDo e T s) (k : ∀ u, T u → U u) :
    a.thenDo e U s := by
  refine ⟨h.1,fun r z i => ?_⟩
  obtain ⟨q,t⟩ := h.2 r z i
  exact ⟨q,fun f => k _ (t f)⟩

theorem chain_mono (h : chain e w T s) (k : ∀ u, T u → U u) : chain e w U s := by
  induction w generalizing s with
  | nil => exact k _ h
  | cons a w ih => exact Law.thenDo.mono h (fun _ t => ih t)

/-- A point from which no demand on another lane arises. -/
def quiet (e : Env Nat L) : Law L where
  before := Ready e
  afterStep := fun _ r _ => r = ⟨[],[]⟩

theorem quiet_of_valid (h : Ready e s)
    (k : ∀ r z, Valid e s r z → r = ⟨[],[]⟩ ∧ T z) : (quiet e).thenDo e T s := by
  refine ⟨h,fun r z a => ?_⟩
  obtain ⟨h₁,h₂⟩ := k _ _ (h.valid a)
  exact ⟨h₁,fun _ => h₂⟩

/-- An arbitrary finite witness. No choice of a canonical machine
state for a program-order prefix is required. -/
structure Trace (e : Env Nat L) (rs : List (StepOut L)) where
  st : Nat → State
  step : ∀ ⦃i r⦄, rs[i]? = some r → Issued e (st i) r (st (i+1))

variable {rs : List (StepOut L)}

theorem trace_of_run (h : RunBy (Issued e) s rs z) :
    ∃ x : Trace e rs, x.st 0 = s ∧ x.st rs.length = z := by
  induction rs generalizing s with
  | nil => subst z; exact ⟨⟨fun _ => s,by simp⟩,rfl,rfl⟩
  | cons r rs ih =>
    obtain ⟨u,hstep,h⟩ := h
    obtain ⟨x,hu,hz⟩ := ih h
    let st : Nat → State := fun j => match j with | 0 => s | i+1 => x.st i
    have step : ∀ ⦃i y⦄, (r :: rs)[i]? = some y → Issued e (st i) y (st (i+1)) := by
      rintro (_|i) y hy
      · change some r = some y at hy
        cases hy
        change Issued e s r (x.st 0)
        rwa [hu]
      · exact x.step (i := i) hy
    exact ⟨⟨st, step⟩, rfl, hz⟩

namespace Trace
variable (x : Trace e rs) {b i j : Nat}

/-- Which of a prefix's replies are used. -/
def Through (b : Nat) (w : List (Law L)) (j : Nat) : Prop :=
  ∀ ⦃i a r⦄, i < j → w[i]? = some a → rs[b+i]? = some r →
    a.accepts (x.st (b+i)) r (x.st (b+i+1))

theorem rest (h : chain e w T (x.st b)) (hp : x.Through b w j)
    (hj : b + j ≤ rs.length) (hw : j ≤ w.length) : chain e (w.drop j) T (x.st (b+j)) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    have earlier : x.Through b w j :=
      fun _ _ _ hi => hp (Nat.lt_succ_of_lt hi)
    have ready := ih earlier (by omega) (by omega)
    have inside : j < w.length := hw
    have hit := List.getElem?_eq_getElem (l := rs) (by omega : b + j < rs.length)
    rw [List.drop_eq_getElem_cons inside,chain_cons] at ready
    exact (ready.2 _ _ (x.step hit)).2
      (hp (Nat.lt_succ_self _) (List.getElem?_eq_getElem inside) hit)

theorem at_row (h : chain e w T (x.st b)) (hp : x.Through b w j)
    (hj : b + j ≤ rs.length) (ha : w[j]? = some a) :
    a.thenDo e (chain e (w.drop (j+1)) T) (x.st (b+j)) := by
  obtain ⟨hlt,rfl⟩ := List.getElem?_eq_some_iff.mp ha
  have ready := x.rest h hp hj hlt.le
  rwa [List.drop_eq_getElem_cons hlt, chain_cons] at ready

theorem after (h : chain e w T (x.st b)) (hp : x.Through b w j)
    (ha : w[j]? = some a) (hr : rs[b+j]? = some r) :
    a.afterStep (x.st (b+j)) r (x.st (b+j+1)) := by
  have hlt : b+j < rs.length := (List.getElem?_eq_some_iff.mp hr).1
  exact ((x.at_row h hp hlt.le ha).2 r _ (x.step hr)).1

theorem finish (h : chain e w T (x.st b)) (hp : x.Through b w w.length)
    (hj : b + w.length ≤ rs.length) : T (x.st (b+w.length)) := by
  simpa using x.rest h hp hj le_rfl

end Trace

end Lachesis.Project
