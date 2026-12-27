import Kernels.SparseAttention.BankFenceRule

namespace Lachesis.SparseAttention.Memory.Fences
open Front

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {i j m n o p : Nat} {q last : Tree} {rs : List Rec} {ts : List (Option Tree.Item)}
    {fs : List Fence} {a : Action} {next : Told → Pick → Tree}
    {op : AsyncOp} {e : H.E}

theorem Checks.suffix (h : Checks q)
    (path : (Tree.plan (env k d t)).Path m q rs ts n last) : Checks last := by
  induction path with
  | nil => exact h
  | skip bad _ _ => cases bad
  | @does _ _ _ tag _ _ _ _ _ _ hd _ ih =>
    cases tag with
    | none => obtain ⟨_,rfl,rfl⟩ := hd; exact ih h
    | some x =>
      obtain ⟨_,_,rfl,_,_,rfl,rfl⟩ := hd
      cases h with | step _ _ more => exact ih (more _ _)

inductive Seen (H : History k d) (t : Thread k) (j : Nat) : Nat → List Fence → Prop
  | nil {i : Nat} : Seen H t j i []
  | cons {i l : Nat} {f : Fence} {fs : List Fence} {e : H.E} (lo : i ≤ l) (hi : l < j)
      (event : H.X.ev e = .own t (t,l) 0 (.fence f)) (tail : Seen H t j (l+1) fs) :
      Seen H t j i (f :: fs)

theorem Seen.mono {l : Nat} (h : Seen H t j i fs) (le : l ≤ i) : Seen H t j l fs := by
  cases h with
  | nil => exact .nil
  | cons lo hi ev tail => exact .cons (le.trans lo) hi ev tail


def AboutToIssue : Tree → Prop
  | .ask a _ => ∃ m u v r, a.effect m u v r ∧ ∃ st ∈ r.own, ∃ op, Ev.issue op ∈ st
  | .done => False

theorem Ahead.seen (h : Ahead fs q)
    (path : (Tree.plan (env k d t)).Path m q rs ts n last)
    (issued : AboutToIssue last) (past : H.Past t j) (len : i+rs.length = j)
    (hit : ∀ l r, rs[l]? = some r → (H.runs t)[i+l]? = some r) :
    Seen H t j i fs := by
  induction path generalizing fs i with
  | nil =>
    cases h with
    | nil => exact .nil
    | fence | wait =>
      obtain ⟨_,_,_,_,rfl,st,hs,op,hop⟩ := issued
      simp at hs
      rcases hs with rfl|rfl <;> simp at hop
  | skip bad _ _ => cases bad
  | @does m q r tag _ _ rs ts n last hd _ ih =>
    rw [List.length_cons] at len
    have after : ∀ l r, rs[l]? = some r → (H.runs t)[i+1+l]? = some r := by
      intro l r hl
      rw [show i+1+l=i+(l+1) by omega]
      exact hit (l+1) _ hl
    have step : (H.runs t)[i]? = some r := hit 0 _ rfl
    cases tag with
    | none =>
      obtain ⟨_,rfl,rfl⟩ := hd
      exact (ih h issued (by omega) after).mono (by omega)
    | some x =>
      obtain ⟨a,b,rfl,node,_,rfl,rfl⟩ := hd
      cases h with
      | nil => exact .nil
      | wait more => exact (ih more issued (by omega) after).mono (by omega)

      | @fence f fs q more =>
        have hr : r = ⟨[[.fence f]],[]⟩ := node.2.2.2
        rw [hr] at step
        obtain ⟨e,he⟩ := past i (by omega) i le_rfl (p := 0) (q := 0)
          (z := .fence f) (by rw [own_at step];rfl)
        exact .cons le_rfl (by omega) he (ih more issued (by omega) after)

end Lachesis.SparseAttention.Memory.Fences

