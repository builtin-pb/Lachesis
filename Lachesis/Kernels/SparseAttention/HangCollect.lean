import Kernels.SparseAttention.HangCut

/-! # Cutting a lane schedule at an arbitrary partial execution -/

namespace Lachesis.SparseAttention.Progress
open Front Stall

variable {k : KLaunch} {d : KDecoded} {H : History k d} {S : Stall k d} {t : Thread k}
  {i m n p : Nat} {ps qs : List Point} {tree last : Tree}
  {rs : List Rec} {ts : List (Option Tree.Item)}

private theorem collect (start : Cut H t i m ps) (plan : itinerary H t = ps ++ qs)
    (course : Course H t m qs tree) (path : (Tree.plan (env k d t)).Path m tree rs ts n last)
    (hits : ∀ j r, rs[j]? = some r → (H.runs t)[i+j]? = some r ∧ H.Here t (i+j))
    (tags : ∀ j x, ts[j]? = some (some x) → ∀ op, x.act.tick = some op → H.AtTick t (i+j) op) :
    ∃ as bs, itinerary H t = as ++ bs ∧ Cut H t (i+rs.length) n as ∧ Course H t n bs last := by
  induction path generalizing i ps qs with
  | nil => exact ⟨_,_,plan,start,course⟩
  | skip h _ _ => cases h
  | @does m q r tag m' q' rs ts n last hd rest ih =>
    obtain ⟨hr,here⟩ := hits 0 r rfl
    have more : ∀ j r, rs[j]? = some r →
        (H.runs t)[i+1+j]? = some r ∧ H.Here t (i+1+j) := by
      intro j r h
      rw [show i+1+j = i+(j+1) by omega]
      exact hits (j+1) r h
    have tail : ∀ j x, ts[j]? = some (some x) → ∀ op, x.act.tick = some op →
        H.AtTick t (i+1+j) op := by
      intro j x h
      rw [show i+1+j = i+(j+1) by omega]
      exact tags (j+1) x h
    rw [List.length_cons,show i+(rs.length+1) = i+1+rs.length by omega]

    cases tag with
    | none =>
      obtain ⟨rfl,rfl,rfl⟩ := hd
      exact ih (start.quiet hr) plan course more tail
    | some x =>
      obtain ⟨act,child,rfl,node,good,rfl,rfl⟩ := hd
      obtain rfl := node.2.2.1.symm
      cases course with
      | step pt rule cont =>
        have emitted := rule.effect _ _ _ node.2.2.2 (.inl good.1)
        have tick := tags 0 x rfl
        rw [node.2.1] at tick
        exact ih (start.step plan hr here rule emitted tick)
          (by rw [List.append_assoc]; exact plan) (cont i x hr node good) more tail

theorem cut (pre : Prefix S t i m last ts) (hi : i ≤ (S.runs t).length) :
    ∃ as bs, itinerary S.H t = as ++ bs ∧ Cut S.H t i m as ∧ Course S.H t m bs last := by
  have hits : ∀ j r, ((S.runs t).take i)[j]? = some r →
      (S.runs t)[0+j]? = some r ∧ S.H.Here t (0+j) := by
    intro j r h
    rw [List.getElem?_take] at h
    split at h
    · rename_i hj
      rw [Nat.zero_add]
      exact ⟨h,pre.past j hj⟩
    · contradiction
  have tags : ∀ j x, ts[j]? = some (some x) → ∀ op, x.act.tick = some op →
      S.H.AtTick t (0+j) op := by
    intro j x hx op he
    obtain ⟨hr,eff,_,next,left,_⟩ := Tree.position pre.path hx
    have hj := (List.getElem?_eq_some_iff.mp hr).1
    rw [List.length_take,min_eq_left hi] at hj
    rw [List.take_take,min_eq_left hj.le] at left
    rw [Nat.zero_add]
    have hit := (hits j _ hr).1
    rw [Nat.zero_add] at hit
    exact ⟨_,_,_,_,_,left,hit,⟨rfl,rfl,rfl,eff⟩,he⟩

  have result := collect (Cut.initial S.H t) (by simp) (program S.H t) pre.path hits tags
  rw [Nat.zero_add,List.length_take,min_eq_left hi] at result
  exact result

end Lachesis.SparseAttention.Progress
#print axioms Lachesis.SparseAttention.Progress.cut
