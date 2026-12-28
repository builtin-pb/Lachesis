import Kernels.SpeculativeTree.FinePhase

/-! # Splicing tracks and reindexing their actions -/

namespace Lachesis.SpeculativeTree.History
open Front Exec Flow

def shift (j : Nat) (rs : List (Nat × Record)) := rs.map fun p => (j+p.1,p.2)

namespace Phase
variable {e : Env Reg Location} {g h : Record → Prop} {s : State} {rs : List Record}
  {i j k pc m : Nat} {b : Regs} {xs ys : List (Nat × Record)}

private theorem reindex {T : Track e g} {U : Track e h}
    (P : T.Path 0 j xs)
    (hs : ∀ i < j, U.state (k+i) = T.state i) (hr : ∀ i < j, U.recd (k+i) = T.recd i) :
    U.Path k (k+j) (shift k xs) := by
  induction P with
  | nil => exact .nil
  | @silent a _ _ live eq ih =>
    have Q := ih (fun _ h => hs _ (Nat.lt_succ_of_lt h)) (fun _ h => hr _ (Nat.lt_succ_of_lt h))
    exact Q.silent (by rw [hs a (Nat.lt_succ_self _)]; exact live)
      ((hr a (Nat.lt_succ_self _)).trans eq)
  | @act a _ r _ live eq ih =>
    have Q := ih (fun _ h => hs _ (Nat.lt_succ_of_lt h)) (fun _ h => hr _ (Nat.lt_succ_of_lt h))
    simp only [shift,List.map_append,List.map_cons,List.map_nil]
    exact Q.act (by rw [hs a (Nat.lt_succ_self _)]; exact live)
      ((hr a (Nat.lt_succ_self _)).trans eq)

variable (T : Track e g) (j : Nat) (Q : Phase e h (T.state j) rs)

private def splice (a b : Nat → α) (j i : Nat) := if i < j then a i else b (i-j)

def join : Track e (fun _ => True) where
  state := splice T.state Q.state j
  recd := splice T.recd Q.recd j
  prefer := fun _ _ => trivial
  next := by
    intro i
    unfold splice
    rcases lt_trichotomy (i+1) j with a|a|a
    · rw [ite_eq_left a,ite_eq_left (show i < j by omega),ite_eq_left (show i < j by omega)]
      exact T.next i
    · rw [ite_eq_right (not_lt_of_ge a.ge),show i+1-j = 0 by omega,Q.start,
        ite_eq_left (show i < j by omega),ite_eq_left (show i < j by omega),←a]
      exact T.next i
    · have he : ¬i < j := by omega
      rw [ite_eq_right a.not_gt,ite_eq_right he,ite_eq_right he,show i+1-j = i-j+1 by omega]
      exact Q.next (i-j)

theorem state_left (hi : i ≤ j) : (join T j Q).state i = T.state i := by
  change splice T.state Q.state j i = _
  rcases hi.lt_or_eq with hi|rfl
  · exact ite_eq_left hi
  · simp [splice,Q.start]

theorem recd_left (hi : i < j) : (join T j Q).recd i = T.recd i := ite_eq_left hi

theorem state_right (i : Nat) : (join T j Q).state (j+i) = Q.state i := by
  simp [join,splice]

theorem recd_right (i : Nat) : (join T j Q).recd (j+i) = Q.recd i := by
  simp [join,splice]

theorem walk (P : T.Path 0 j xs) (R : Q.toTrack.Walk 0 k pc m b ys) :
    (join T j Q).Walk 0 (j+k) pc m b (xs ++ shift j ys) := by
  have left : (join T j Q).Path 0 j xs := by
    have z := reindex (U:=join T j Q) (k:=0) P
      (fun i h => by rw [zero_add,state_left _ _ _ h.le])
      (fun i h => by rw [zero_add,recd_left _ _ _ h])
    simpa [shift] using z
  exact ⟨left.append (reindex R.path (fun i _ => state_right T j Q i)
    (fun i _ => recd_right T j Q i)),by rw [state_right]; exact R.here⟩

end Phase
end Lachesis.SpeculativeTree.History
