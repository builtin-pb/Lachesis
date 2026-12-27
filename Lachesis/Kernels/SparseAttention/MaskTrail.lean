import Kernels.SparseAttention.AtTick
import Kernels.SparseAttention.OutputCoverage

/-! # The actual indices of the mask producer

A producer has no arithmetic choice affecting its control flow. To
exclude additional stores we retain the silent gaps, as well as the
positions of the visible actions. -/

namespace Lachesis.SparseAttention.MaskRole
open Front

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k} {i j m n : Nat}
    {a : Action} {next : Told → Pick → Tree} {q last : Tree} {rs : List Rec}
    {ts : List (Option Tree.Item)}

inductive Trail (H : History k d) (t : Thread k) : Nat → Tree → Prop
  | done {i : Nat} (empty : ∀ j, i ≤ j → ∀ r, (H.runs t)[j]? = some r → r = ⟨[],[]⟩) :
      Trail H t i .done
  | ask {i j m : Nat} {a : Action} {next : Told → Pick → Tree} {x : Tree.Item}
      (le : i ≤ j) (gap : ∀ l, i ≤ l → l < j → (H.runs t)[l]? = some ⟨[],[]⟩)
      (hit : (H.runs t)[j]? = some x.recd) (node : x.AtNode m a x.recd)
      (tick : ∀ op, a.tick = some op → H.AtTick t j op)
      (more : Trail H t (j+1) (next x.told x.pick)) : Trail H t i (.ask a next)

namespace Trail

private theorem silent (hr : (H.runs t)[i]? = some ⟨[],[]⟩) (tail : Trail H t (i+1) q) :
    Trail H t i q := by
  cases tail with
  | done empty =>
    refine .done ?_
    intro j hj r h
    rcases hj.eq_or_lt with rfl | lt
    · exact Option.some.inj (h.symm.trans hr)
    · exact empty j lt _ h
  | ask le gap hit node tick more =>
    refine .ask (by omega) ?_ hit node tick more
    intro l hl hi
    rcases hl.eq_or_lt with rfl|lt
    · exact hr
    · exact gap l lt hi

private theorem of_path (path : (Tree.plan (env k d t)).Path m q rs ts n last)
    (end_ : last = .done) (take : ∀ j, (H.runs t)[i+j]? = rs[j]?)
    (tick : ∀ j x, ts[j]? = some (some x) → ∀ op, x.act.tick = some op → H.AtTick t (i+j) op) :
    Trail H t i q := by
  induction path generalizing i with
  | nil =>
    subst end_
    refine .done ?_
    intro j hj r hit
    have h := take (j-i)
    rw [Nat.add_sub_of_le hj,hit] at h
    cases h
  | skip h _ _ => cases h
  | @does m q r tg u v rs ts n last h _ ih =>
    have tail : Trail H t (i+1) v := by
      refine ih end_ ?_ ?_
      · intro j
        rw [show i+1+j = i+(j+1) by omega,take]; rfl
      · intro j x hx
        rw [show i+1+j = i+(j+1) by omega]
        exact tick (j+1) x hx
    have hr : (H.runs t)[i]? = some r := take 0
    cases tg with
    | none =>
      obtain ⟨rfl,_,rfl⟩ := h
      exact silent hr tail
    | some x =>
      obtain ⟨a,next,rfl,node,_,_,rfl⟩ := h
      obtain rfl := node.2.2.1.symm
      exact .ask le_rfl (by intro l hl h; omega) hr node
        (fun op he => tick 0 x rfl op (by rw [node.2.1,he])) tail

theorem skip (h : ∃ i, Trail H t i (.ask a fun _ _ => q)) : ∃ i, Trail H t i q := by
  obtain ⟨_,h⟩ := h
  cases h with
  | ask _ _ _ _ _ more => exact ⟨_,more⟩

theorem start (paths : H.Paths) (live : H.runs t ≠ []) (hw : wp t = 9) (hl : ln t < 8) :
    ∃ i, Trail H t i (Tree.maskRows t t.1 0 0 (tasks k H.runs t.1)) := by
  obtain ⟨ts,n,h⟩ := paths t live
  have root : ∃ i, Trail H t i (Tree.program t (tasks k H.runs t.1)) :=
    ⟨0,of_path h rfl (by simp) (by intro j x hx op he; rw [Nat.zero_add]; exact History.at_tick h hx he)⟩
  unfold Tree.program Tree.prologue Tree.prepare Tree.dispatch Tree.producers Tree.warpNine at root
  simp only [hw,hl,↓reduceIte,show ¬(9 < 4) by decide,show ¬(9 < 8) by decide,
    show (9 : Nat) ≠ 2 by decide,show (9 : Nat) ≠ 1 by decide,show (9 : Nat) ≠ 0 by decide] at root
  exact skip (skip (skip (skip (skip (skip (skip (skip root)))))))

end Trail
end Lachesis.SparseAttention.MaskRole
#print axioms Lachesis.SparseAttention.MaskRole.Trail.start
