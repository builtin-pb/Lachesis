import Kernels.SparseAttention.GuideMeet
import Kernels.SparseAttention.StartPath

/-! # Producer loops

Every body round consumes one scheduler reply, including the final
failed reply. The caller supplies just the meetings in that round. -/

namespace Lachesis.SparseAttention.History.Ready
open Front CLC

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
  {m p n : Nat} {cs : List Call} {q : Tree}

theorem batch {f : Nat → Tree → Tree}
    (step : ∀ j < n, ∀ q, H.Ready t m p cs q → H.Ready t m p cs (f j q))
    (more : H.Ready t m p cs q) :
    H.Ready t m p cs ((List.range n).foldr f q) := by
  suffices ∀ xs : List Nat, (∀ j ∈ xs, j < n) → H.Ready t m p cs (xs.foldr f q) from
    this _ fun _ hj => List.mem_range.mp hj
  intro xs
  induction xs with
  | nil => exact fun _ => more
  | cons j xs ih =>
    intro all
    exact step j (all _ (.head _)) _ (ih fun l hl => all l (.tail _ hl))

theorem issued {a : Action} (no : a.meets = 0)
    (event : ∀ u v r, a.effect m u v r → ∃ y, r.own = [[.issue y]])
    (ok : ∀ u v, a.check u v) (more : H.Ready t m p cs q) :
    H.Ready t m p cs (.ask a fun _ _ => q) := by
  refine solo no ?_ (fun _ _ => ok _ _) (fun _ _ => more)
  intro x h
  obtain ⟨_,he⟩ := event x.told x.pick x.recd h.2.2.2
  exact ⟨by simp [he],by simp [receipt,he],by simp [StepOut.fails,he]⟩

theorem route (body : Nat → Nat → Nat → List Nat → Tree) (calls : Nat → List Call)
    (cost : Nat) (zero : calls 0 = []) (empty : ∀ r p I, body r p I [] = Tree.exit)
    (step : ∀ r p I raw (xs : List Nat) m, r < rows k → (tasks k H.runs t.1)[p]? = some raw →
      H.Ready t (m+cost) (p+1) (calls xs.length)
        (body ((clcAnswer k.clusters raw).bind id |>.getD 0) (p+1) (I+tiles k r) xs) →
      H.Ready t m p (calls (xs.length+1)) (body r p I (raw::xs))) :
    H.Ready t m 0 (calls (tasks k H.runs t.1).length) (body t.1 0 0 (tasks k H.runs t.1)) := by
  have go {xs r} (jobs : Jobs k r xs) (hr : r < rows k) (p I m : Nat)
      (suffix : ∀ j, (tasks k H.runs t.1)[p+j]? = xs[j]?) :
      H.Ready t m p (calls xs.length) (body r p I xs) := by
    induction jobs generalizing p I m with
    | stop =>
      refine step _ _ _ _ [] m hr (suffix 0) ?_
      rw [empty,List.length_nil,zero]
      exact exit
    | @next r raw j rest width ans valid tail ih =>
      refine step _ _ _ _ rest m hr (suffix 0) ?_
      rw [ans]
      refine ih valid _ _ _ ?_
      intro l
      rw [show p+1+l = p+(l+1) by omega,suffix]
      rfl
  exact go (H.setup.tasks_jobs H.issued.2.2 t.1) (H.setup.cta t) 0 0 m (fun j => by simp)

end Lachesis.SparseAttention.History.Ready
