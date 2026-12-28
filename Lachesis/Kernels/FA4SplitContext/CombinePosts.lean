import Kernels.FA4SplitContext.CombineStart

/-! # The stores separating the last butterfly from the second CTA arrival -/

namespace Lachesis.FA4SplitContext.Combine
open Front Flow Prepare
open Dispatch (Location)
variable {S : Launches} {c : Call} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {i j k n l m b pc : Nat} {R : Replies}

def answers (R : Replies) (t : S.Thread) (d : Nat) :=
  Result (R.padded d) R.max R.sums (S.prog.env t).lane

def weightStore (R : Replies) (t : S.Thread) (d : Nat) :=
  store 299 (logBytes t) (fun w => ∃ l, answers R t d l w)

def indexStore (R : Replies) (t : S.Thread) (d : Nat) :=
  Prepare.write 304 (indexBytes t) (lastSplit (R.padded d) (S.prog.env t).lane)

def lseStore (R : Replies) (t : S.Thread) (c : Call) (p : Launched) (b : Nat) :=
  store 322 (source c p.ℓ .lse (4*c.logIndex (token c t b) (head c t b) 0) 4)
    (fun l => ∃ w, answers R t (c.count b) l w)

def posts (R : Replies) (t : S.Thread) (c : Call) (p : Launched) (b : Nat) :=
  weightStore R t (c.count b) ::
    (if t.2.2.val%32 = 0 then [indexStore R t (c.count b), lseStore R t c p b] else [])

noncomputable def secondBar (t : S.Thread) (c : Call) (p a : Launched) (b : Nat) :=
  firstBar t c p a b + 17 + (if t.2.2.val%32 = 0 then 3 else 1)

theorem end_posts : firstBar t c p a b+17+(posts R t c p b).length = secondBar t c p a b := by
  unfold secondBar posts
  split <;> rfl

theorem shape_posts :
    (trace t c p a b R).drop (firstBar t c p a b + 17) =
      posts R t c p b ++ (barrier (S.prog.env t) 323 ::
        Prepare.read 324 (indexBytes t) (lastSplit (R.padded (c.count b)) 0) ::
        R.ending c p.ℓ t (token c t b) (head c t b) (c.count b)) := by
  rw [unfolded,firstBar,← List.drop_drop,List.drop_left]
  simp only [reduction,leader,posts]
  split <;> rfl

theorem after_posts :
    (trace t c p a b R).drop (secondBar t c p a b) =
      barrier (S.prog.env t) 323 ::
      Prepare.read 324 (indexBytes t) (lastSplit (R.padded (c.count b)) 0) ::
      R.ending c p.ℓ t (token c t b) (head c t b) (c.count b) := by
  rw [← end_posts (R:=R),← List.drop_drop,shape_posts,List.drop_left]

theorem post_entry (hi : i < (posts R t c p b).length) :
    (trace t c p a b R)[firstBar t c p a b+17+i]? = (posts R t c p b)[i]? := by
  rw [← List.getElem?_drop,shape_posts,List.getElem?_append_left hi]

theorem weight_entry :
    (trace t c p a b R)[firstBar t c p a b + 17]? = some (weightStore R t (c.count b)) :=
  post_entry (i:=0) (Nat.succ_pos _)

theorem index_entry (lead : t.2.2.val%32 = 0) :
    (trace t c p a b R)[firstBar t c p a b + 18]? = some (indexStore R t (c.count b)) := by
  have hi : 1 < (posts R t c p b).length := by simp [posts,lead]
  rw [show firstBar t c p a b + 18 = firstBar t c p a b + 17 + 1 by omega,post_entry hi,
    posts,if_pos lead]
  rfl

theorem second_index :
    (trace t c p a b R)[secondBar t c p a b]? = some (barrier (S.prog.env t) 323) := by
  have h := congrArg (fun xs => xs[0]?) (after_posts (t:=t) (c:=c) (p:=p) (a:=a) (b:=b) (R:=R))
  simpa only [List.getElem?_drop,Nat.add_zero,List.getElem?_cons_zero] using h

theorem index_read :
    (trace t c p a b R)[secondBar t c p a b + 1]? = some
      (Prepare.read 324 (indexBytes t) (lastSplit (R.padded (c.count b)) 0)) := by
  rw [← List.getElem?_drop,after_posts]
  rfl

theorem post_at {x : Entry Location}
    (lo : firstBar t c p a b+17 ≤ i) (hi : i < secondBar t c p a b)
    (hx : (trace t c p a b R)[i]? = some x) :
    (i = firstBar t c p a b + 17 ∧ x = weightStore R t (c.count b)) ∨
    (t.2.2.val%32 = 0 ∧ i = firstBar t c p a b + 18 ∧ x = indexStore R t (c.count b)) ∨
    (t.2.2.val%32 = 0 ∧ i = firstBar t c p a b + 19 ∧ x = lseStore R t c p b) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le lo
  rw [← end_posts (R:=R)] at hi
  have hk := Nat.lt_of_add_lt_add_left hi
  rw [post_entry hk] at hx
  unfold posts at hk hx
  split at hk
  next lead =>
    rw [if_pos lead] at hx
    change k < 3 at hk
    interval_cases k <;> simp at hx <;> subst x <;> simp [lead]
  next lead =>
    rw [if_neg lead] at hx
    have : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hk)
    subst k
    cases hx
    exact .inl ⟨rfl,rfl⟩

end Lachesis.FA4SplitContext.Combine
