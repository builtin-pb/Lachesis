import Kernels.SparseAttention.AnswerProjection

/-! # Count the completed reply waits at each scheduler action -/

namespace Lachesis.SparseAttention.Progress
open Front

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
  {i n m r p : Nat} {op : MbOp} {z : Job} {xs ys : List MbOp}

def Numbered (t : Thread k) (n : Nat) : MbOp → Prop
  | .wait o p => (o = 229624 ∧ p = n+1) ∨ (o = 229632 ∧ p = n ∧ t.2.val = 296)
  | .arrive o p s => (o = 229624 ∧ p = n ∧ s < 2 ∧ t.2.val = 296) ∨
      (o = 229632 ∧ p+1 = n ∧ s = CLC.chair t)

private theorem part {a b : List MbOp} (h : a ++ b = xs ++ op :: ys) :
    (∃ tail, a = xs ++ op :: tail) ∨
    ∃ rest, b = rest ++ op :: ys ∧ xs = a ++ rest := by
  induction a generalizing xs with
  | nil => exact .inr ⟨xs,h,rfl⟩
  | cons x a ih =>
    cases xs with
    | nil =>
      cases h
      exact .inl ⟨_,rfl⟩
    | cons y ys =>
      obtain ⟨rfl,eq⟩ := List.cons.inj h
      rcases ih eq with ⟨_,rfl⟩|⟨r,e,rfl⟩
      · exact .inl ⟨_,rfl⟩
      · exact .inr ⟨r,e,rfl⟩

private theorem within_packet (h : packet t n = xs ++ op :: ys) :
    Numbered t (n + xs.countP CLC.response) op := by
  unfold packet at h
  split at h
  · rename_i sched
    have lane : t.2.val = 296 := by unfold wp ln at sched;omega
    rcases xs with _|⟨_,_|⟨_,_|⟨_,_|⟨_,_|⟨_,xs⟩⟩⟩⟩⟩ <;>
      simp at h
    all_goals repeat' rcases h with ⟨rfl,h⟩
    all_goals simp [Numbered,CLC.response,lane,List.countP_cons]
  · rcases xs with _|⟨_,_|⟨_,xs⟩⟩ <;> simp at h
    all_goals repeat' rcases h with ⟨rfl,h⟩
    all_goals simp [Numbered,CLC.response,List.countP_cons]

theorem numbering (hr : Shield.Reader t) {I : Nat} {rs : List Nat}
    (h : ((route k r n I rs).flatMap (rowTicks t)).filter clc = xs ++ op :: ys) :
    Numbered t (n + xs.countP CLC.response) op := by
  induction rs generalizing r n I xs with
  | nil => simp [route] at h
  | cons x rs ih =>
    rw [route,List.flatMap_cons,List.filter_append,row_packet hr] at h
    rcases part h with ⟨_,e⟩|⟨rest,e,rfl⟩
    · exact within_packet e
    change Numbered t (n + (packet t n ++ rest).countP CLC.response) op
    have one : (packet t n).countP CLC.response = 1 := by unfold packet; dsimp only; split <;> rfl
    rw [List.countP_append,one,← Nat.add_assoc]
    exact ih e

end Lachesis.SparseAttention.Progress

