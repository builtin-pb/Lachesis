import Kernels.SparseAttention.HangRank

/-! # Reading the mbarrier subsequence of any lane path -/

namespace Lachesis.SparseAttention.Progress
open Front

def ops (ps : List Point) := ps.filterMap fun z => z.kind.op
def ticks (ts : List (Option Tree.Item)) := ts.filterMap fun z => z.bind fun x => x.act.tick

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {m n i : Nat} {tree last : Tree} {ps : List Point}
    {rs : List Rec} {ts : List (Option Tree.Item)}

@[simp] theorem ops_append (as bs : List Point) : ops (as ++ bs) = ops as ++ ops bs := by
  simp [ops]

theorem Course.residual (course : Course H t m ps tree)
    (path : (Tree.plan (env k d t)).Path m tree rs ts n last)
    (hit : ∀ (j : Nat) r, rs[j]? = some r → (H.runs t)[i+j]? = some r) :
    ∃ tail, Course H t n tail last ∧ ops ps = ticks ts ++ ops tail := by
  induction path generalizing ps i with
  | nil => exact ⟨_,course,rfl⟩
  | skip h _ _ => cases h
  | @does m q r tg m' q' rs ts n last h _ ih =>
    have step := hit 0 r rfl
    have after : ∀ (j : Nat) r, rs[j]? = some r → (H.runs t)[i+1+j]? = some r := by
      intro j y hj
      rw [show i+1+j = i+(j+1) by omega]
      exact hit (j+1) _ hj
    cases tg with
    | none =>
      obtain ⟨rfl,rfl,rfl⟩ := h
      exact ih course after
    | some x =>
      obtain ⟨a,child,rfl,node,good,rfl,rfl⟩ := h
      obtain rfl := node.2.2.1.symm
      cases course with
      | step pt rule more =>
        obtain ⟨tail,c,eq⟩ := ih (more _ x step node good) after
        refine ⟨_,c,?_⟩
        rw [ops_append,eq]
        simp only [ticks,List.filterMap_cons,Option.bind_some,node.2.1,rule.tick]
        cases pt with
        | none => rfl
        | some z =>
          cases z with
          | mk _ kind => cases kind <;> rfl

theorem Course.ticks (course : Course H t m ps tree)
    (path : (Tree.plan (env k d t)).Path m tree ((H.runs t).take i) ts n last) :
    ∃ rest, ops ps = Progress.ticks ts ++ rest ∧
      (∀ a next, last = .ask a next → ∀ op, a.tick = some op → rest.head? = some op) ∧
      (last = .done → rest = []) := by
  have read : ∀ (j : Nat) r, ((H.runs t).take i)[j]? = some r →
      (H.runs t)[0+j]? = some r := by
    intro j y hy
    rw [List.getElem?_take] at hy
    rw [Nat.zero_add]
    split at hy
    · exact hy
    · contradiction
  obtain ⟨tail,c,eq⟩ := course.residual path read
  refine ⟨_,eq,?_,?_⟩
  · rintro a next rfl w tick
    cases c with
    | step pt rule more =>
      rw [rule.tick] at tick
      cases pt with
      | none => cases tick
      | some z =>
        change z.kind.op = some w at tick
        simp [ops,tick]
  · rintro rfl
    cases c
    rfl

end Lachesis.SparseAttention.Progress
#print axioms Lachesis.SparseAttention.Progress.Course.ticks
