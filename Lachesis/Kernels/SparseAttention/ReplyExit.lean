import Kernels.SparseAttention.AnswerNumber
import Kernels.SparseAttention.Walked
import Kernels.SparseAttention.CancelTask

/-! # At the scheduler's exit each request has a corresponding reply wait -/

namespace Lachesis.SparseAttention.CLC
open Front Progress

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
  {xs : List Nat} {r p n m j i : Nat} {ts : List (Option Tree.Item)}
  {rs : List Rec} {q : Tree} {e : Env Nat Loc}

private inductive PendingReplies : Nat → Tree → Prop
  | exit : PendingReplies 0 Tree.exit
  | off {a : Action} {next : Told → Pick → Tree} {n : Nat}
      (no : a.tick.any response = false) (more : ∀ u v, PendingReplies n (next u v)) :
      PendingReplies n (.ask a next)
  | on {a : Action} {next : Told → Pick → Tree} {n : Nat}
      (yes : a.tick.any response = true) (more : ∀ u v, PendingReplies n (next u v)) :
      PendingReplies (n+1) (.ask a next)

private theorem remaining (k : KLaunch) (c r p : Nat) (xs : List Nat) :
    PendingReplies xs.length (Tree.scheduler k c r p xs) := by
  induction xs generalizing r p with
  | nil => rw [Tree.scheduler];exact .exit
  | cons x xs ih =>
    rw [Tree.scheduler,List.length_cons]
    iterate 5 refine .off rfl fun _ _ => ?_
    refine .on rfl fun _ _ => ?_
    iterate 2 refine .off rfl fun _ _ => ?_
    exact ih _ _


private theorem schedule (hw : wp t = 9) (hl : ln t = 8) :
    PendingReplies xs.length (Tree.program t xs) := by
  open Lachesis.SparseAttention.Tree in
    simp only [Tree.program,prologue,prepare,dispatch,producers,warpNine,hw,hl,
      show ¬9 < 4 by decide, show ¬9 < 8 by decide, show ¬8 < 8 by decide,
      show 9 ≠ 2 by decide, show 9 ≠ 1 by decide, show 9 ≠ 0 by decide, ↓reduceIte]
  iterate 4 refine .off rfl fun _ _ => ?_
  exact remaining _ _ _ _ _

private theorem end_at (rem : PendingReplies p q)
    (path : (Tree.plan e).Path m q rs ts n .done) :
    ∃ i x, ts[i]? = some (some x) ∧ x.recd = ⟨[[.exit]],[]⟩ ∧
      (ticks (ts.take i)).countP response = p := by
  generalize eq_last : Tree.done = last at path
  induction path generalizing p with
  | nil => cases eq_last; cases rem
  | skip h _ _ => cases h
  | @does m q r tag _ _ rs ts _ _ hd rest ih =>
    cases tag with
    | none =>
      obtain ⟨rfl,rfl,rfl⟩ := hd
      obtain ⟨i,x,hx,hr,h⟩ := ih rem eq_last
      exact ⟨i+1,x,hx,hr,by simpa [ticks] using h⟩
    | some x =>
      obtain ⟨a,next,rfl,⟨rfl,ha,rfl,he⟩,_,rfl,rfl⟩ := hd
      cases rem with
      | exit => exact ⟨0,x,rfl,he,rfl⟩

      | off ht more | on ht more =>
        obtain ⟨i,y,hy,hr,h⟩ := ih (more _ _) eq_last
        refine ⟨i+1,y,hy,hr,?_⟩
        unfold ticks at h ⊢
        simp only [List.take_succ_cons,List.filterMap_cons,Option.bind_some,ha]
        cases eq : a.tick <;> simp [eq,h,List.countP_cons] at ht ⊢ <;> exact ht

theorem scheduler_exit (he : (k.prog d).Executes H.runs H.X) (paths : H.Paths)
    (hw : t.2.val = 296) (live : H.runs t ≠ []) :
    ∃ i e, H.X.ev e = .own t (t,i) 0 .exit ∧
      ((H.runs t).take i).countP (heard t.1) = (answers k H.runs t.1).length := by
  have hw' : wp t = 9 := by unfold wp;omega
  have hl : ln t = 8 := by unfold ln;omega
  obtain ⟨ts,m,path⟩ := paths t live
  obtain ⟨i,x,hx,hr,count⟩ := end_at (schedule hw' hl) path
  obtain ⟨hit,_,_,next,before,_⟩ := Tree.position path hx
  rw [hr] at hit
  obtain ⟨a,ha⟩ := he.own_event (t := t) (i := i) (k := 0) (j := 0)
    (x := .exit) (by rw [own_at hit];rfl)
  refine ⟨i,a,ha,?_⟩
  rw [past_count (i := 0) ((Bank.clock H).course t) before,count,
    H.setup.tasks_at_exit hw' hl path]
  intro j r h
  rw [Nat.zero_add]
  rw [List.getElem?_take] at h
  split at h <;> first | exact h | contradiction

end Lachesis.SparseAttention.CLC

