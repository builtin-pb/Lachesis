import Kernels.SparseAttention.HangItinerary

/-! # Warp rendezvous agree even across differing assignments

Only elected lanes issue or gather. Removing mbarrier operations
leaves precisely the meetings shared by the whole warp. -/

namespace Lachesis.SparseAttention.Progress
open Front

def meetings (ps : List Point) := ps.filter (fun x => x.kind.meets)

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t s : Thread k}
  {n i j p u v r l h : Nat} {ps : List Point} {zs : List Job} {z : Job}

theorem meetings_append (ps qs : List Point) :
    meetings (ps ++ qs) = meetings ps ++ meetings qs := List.filter_append _ _

theorem meetings_flat {α : Type} (xs : List α) (f : α → List Point) :
    meetings (xs.flatMap f) = xs.flatMap (fun x => meetings (f x)) := List.filter_flatMap

theorem meetings_wait {a b : Nat} :
    meetings (wait n a b :: ps) = meetings ps := rfl

theorem meetings_give {a b c : Nat} :
    meetings (give n a b c :: ps) = meetings ps := rfl

theorem meetings_call : meetings (call n :: ps) = call n :: meetings ps := rfl

theorem meetings_bar {b : Bar} : meetings (bar n b :: ps) = bar n b :: meetings ps := rfl

theorem meetings_nil : meetings [] = [] := rfl

theorem meetings_reply : meetings (reply k u z) = [] := rfl

private theorem numbers {xs : List Nat} {a b c f : Nat → Nat} :
    meetings (xs.map fun i => give (a i) (b i) (c i) (f i)) = [] := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem no_credits : meetings (credit k u r j i h) = [] := by
  unfold credit half
  apply numbers

private theorem no_gather : meetings (gather k u r p i j) = [] := by
  unfold gather
  split_ifs <;> simp only [List.nil_append,List.cons_append,meetings_append,
    meetings_wait,no_credits,List.append_nil]

private theorem gather_meets : meetings (gathers t z) =
    [call (time z.I+76),call (time (z.endTile k)+12)] := by
  have elected_ : meetings (electedGather k (wp t-4) z) = [] := by
    unfold electedGather
    split <;> simp [meetings_append,meetings_flat,no_gather,meetings_nil,
      meetings_give,meetings_wait]
  unfold gathers
  split <;> simp [meetings_append,meetings_call,meetings_nil,meetings_reply,elected_]

private theorem issue_meets : meetings (issuer k z) = [] := by
  have reads : meetings ((List.range 8).map fun j => give (time z.I+82+j) 229400 z.p (1+j)) = [] :=
    numbers
  have rep (j : Nat) : meetings (turn z.p (z.I+j) j) = [] := by
    unfold turn score
    split <;> rfl
  unfold issuer query
  simp [meetings_append,meetings_flat,rep,meetings_give,meetings_wait,product,
    meetings_reply,meetings_nil,reads]

private theorem no_masks : meetings (masks k l z) = [] := by
  simp [masks,meetings_flat,meetings_append,meetings_reply,mask,meetings_give,
    meetings_wait,meetings_nil]

private theorem no_rotary : meetings (rotaries k l z) = [] := by
  have one (j : Nat) : meetings (rotary l z.p (z.I+j) j) = [] := by
    unfold rotary
    split <;> rfl
  simp [rotaries,meetings_flat,meetings_append,meetings_reply,one]

theorem meetings_other :
    meetings (other t zs) =
      if wp t < 8 then call 7 :: zs.flatMap (fun z => [call (time z.I+76),
        call (time (z.endTile k)+12)]) else
      if wp t = 8 then [call 7] else [] := by
  have no_schedule (z : Job) : meetings (scheduler k z) = [] := rfl
  unfold other
  split
  · simp [meetings_call,meetings_flat,gather_meets]
  split
  · rename_i h
    rw [ite_eq_right (by omega : wp t ≠ 8)]
    split_ifs <;> simp [meetings_flat,no_masks,no_schedule,meetings_nil]
  split
  · split <;> simp [meetings_call,meetings_flat,issue_meets,meetings_nil]
  · simp [meetings_flat,no_rotary]

end Lachesis.SparseAttention.Progress
#print axioms Lachesis.SparseAttention.Progress.meetings_other
