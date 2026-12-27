import Kernels.SparseAttention.CancelRoute
import Kernels.SparseAttention.Dispatch

/-! # Number the requests in program order

The phase on the scheduler's signal is the number of requests in
the preceding records, including across a partially executed round.
At exit the number issued is exactly the length of the route. -/

namespace Lachesis.SparseAttention.Tree
open Front Flow
variable {k : KLaunch} {t : Thread k} {xs : List Nat}
    {e : Env Nat Loc} {m n p limit : Nat} {a : Action} {next : Told → Pick → Tree}
    {rs : List Rec} {ts : List (Option Item)} {q q' soft : Tree}

private inductive Numbered (limit : Nat) : Nat → Tree → Prop
  | done : Numbered limit limit .done
  | quiet {p : Nat} {a : Action} {next : Told → Pick → Tree}
      (no : ∀ m u v r, a.effect m u v r → askOf r = none)
      (cont : ∀ u v, Numbered limit p (next u v)) :
      Numbered limit p (.ask a next)
  | issue {p : Nat} {a : Action} {next : Told → Pick → Tree}
      (lt : p < limit) (ord : a.tick = some (.arrive 229624 p 1))
      (yes : ∀ m u v r, a.effect m u v r → (askOf r).isSome)
      (cont : ∀ u v, Numbered limit (p+1) (next u v)) :
      Numbered limit p (.ask a next)

private theorem number_scheduler (k : KLaunch) (c r p : Nat) (xs : List Nat)
    (total : p + xs.length = limit) : Numbered limit p (scheduler k c r p xs) := by
  induction xs generalizing p r with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at total
    subst p
    rw [scheduler]
    exact .quiet (by rintro _ _ _ _ rfl; rfl) (fun _ _ => .done)
  | cons x xs ih =>
    rw [List.length_cons] at total
    rw [scheduler]
    iterate 3 refine .quiet (by rintro _ _ _ _ rfl; rfl) (fun _ _ => ?_)
    refine .issue (by omega) rfl (by rintro _ _ _ _ rfl; rfl) (fun _ _ => ?_)
    iterate 4 refine .quiet (by rintro _ _ _ _ rfl; rfl) (fun _ _ => ?_)
    exact ih _ _ (by omega)

private theorem number_meeting {pc arg : Nat} {ord : Bool} {ok : Offers → Bool}
    {tail : Told → Pick → List (List (Ev Loc))} {present : Told → Pick → Bool}
    {check : Told → Pick → Prop} (h : Numbered limit p q) :
    Numbered limit p (.ask (meeting t pc arg ord ok tail present check) fun _ _ => q) := by
  refine .quiet ?_ (fun _ _ => h)
  rintro m u v _ rfl
  unfold meetRecord
  split
  · cases present u v <;> rfl
  · rfl

private theorem number_program (hw : wp t = 9) (hl : ln t = 8) :
    Numbered xs.length 0 (prologue t (dispatch t xs soft)) := by
  simp only [prologue, prepare, dispatch, producers, warpNine, hw, hl,
    show ¬9 < 4 by decide, show ¬9 < 8 by decide, show ¬8 < 8 by decide,
    show 9 ≠ 2 by decide, show 9 ≠ 1 by decide, show 9 ≠ 0 by decide, ↓reduceIte]
  iterate 3 refine number_meeting ?_
  refine .quiet (by rintro _ _ _ _ rfl; rfl) (fun _ _ => ?_)
  exact number_scheduler _ _ _ _ _ (Nat.zero_add _)

private theorem Numbered.path (h : Numbered limit p q)
    (path : (plan e).Path m q rs ts n q') :
    Numbered limit (p + rs.countP (fun r => (askOf r).isSome)) q' := by
  induction path generalizing p with
  | nil => exact h
  | skip hskip _ _ => exact False.elim hskip
  | @does m q r tag _ _ rs _ _ _ hd _ ih =>
    rw [List.countP_cons]
    cases tag with
    | none =>
      obtain ⟨rfl,rfl,rfl⟩ := hd
      simpa [askOf] using ih h
    | some x =>
      obtain ⟨a, next, rfl, ⟨rfl,_,rfl,he⟩, _, rfl, rfl⟩ := hd
      cases h with
      | quiet no cont => simpa [no _ _ _ _ he] using ih (cont x.told x.pick)
      | issue lt ord yes cont =>
        have hh := ih (cont x.told x.pick)
        rw [ite_eq_left (yes _ _ _ _ he)]
        convert hh using 1
        omega

theorem scheduler_phase (hw : wp t = 9) (hl : ln t = 8)
    (path : (plan e).Path m (prologue t (dispatch t xs soft)) rs ts n (.ask a next))
    {u : Told} {v : Pick} {r : Rec} {raw : Nat} (he : a.effect n u v r)
    (ha : askOf r = some raw) :
    let p := rs.countP (fun r => (askOf r).isSome)
    p < xs.length ∧ a.tick = some (.arrive 229624 p 1) := by
  have h := (number_program hw hl).path path
  rw [Nat.zero_add] at h
  generalize rs.countP (fun r => (askOf r).isSome) = p at h ⊢
  cases h with
  | quiet no cont => rw [no _ _ _ _ he] at ha; cases ha
  | issue lt ord yes cont => exact ⟨lt,ord⟩

theorem scheduler_count (hw : wp t = 9) (hl : ln t = 8)
    (path : (plan e).Path m (prologue t (dispatch t xs soft)) rs ts n .done) :
    rs.countP (fun r => (askOf r).isSome) = xs.length := by
  have h := (number_program hw hl).path path
  rw [Nat.zero_add] at h
  generalize xs.length = l at h ⊢
  generalize rs.countP (fun r => (askOf r).isSome) = p at h ⊢
  cases h
  rfl

end Lachesis.SparseAttention.Tree
