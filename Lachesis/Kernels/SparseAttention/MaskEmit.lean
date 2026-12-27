import Kernels.SparseAttention.MaskFree
import Kernels.SparseAttention.Required

/-! # The producer's store and release at a requested visit -/

namespace Lachesis.SparseAttention.MaskRole
open Front

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {i r p s j n I a b : Nat} {q : Tree} {jobs : List Nat}

def Sent (H : History k d) (t : Thread k) (I x : Nat) : Prop :=
  ∃ i j, (H.runs t)[i]? = some (byteRec t I (x%2^8)) ∧ i < j ∧
    H.AtTick t j (.arrive (229576+8*(I%3)) (I/3) (ln t)) ∧ Freed H t I (i+1)

private theorem emitted (tr : ∃ i, Trail H t i (Tree.emitMask t I r j q))
    (after : ∀ l, Trail H t l q → Freed H t I l) :
    Sent H t I (maskByte k r (64*j+8*ln t)) := by
  obtain ⟨i,tr⟩ := Trail.skip tr
  cases tr with
  | ask le gap hit node _ more =>
    have released := bypass more (I := I) (by intro _ _ _ _; exact noWrite rfl) after
    cases more with
    | ask lt _ _ _ tick _ =>
      rw [node.2.2.2] at hit
      exact ⟨_,_,hit,lt,tick _ rfl,released⟩

private theorem emits (tr : ∃ i, Trail H t i (Tree.maskTiles t r q (I+a) a n))
    (lo : a ≤ j) (hi : j < a+n)
    (after : ∀ l, I+a+n ≤ I+j+3 → Trail H t l q → Freed H t (I+j) l) :
    Sent H t (I+j) (maskByte k r (64*j+8*ln t)) := by
  induction n generalizing a with
  | zero => omega
  | succ n ih =>
    simp only [Tree.maskTiles] at tr
    rcases lo.eq_or_lt with rfl|lt
    · refine emitted (Trail.skip tr) ?_
      intro l rest
      exact forward (by omega) rest (fun z h => after z (by omega)) (by omega)
    · have next := Trail.skip (Trail.skip (Trail.skip (Trail.skip tr)))
      rw [show I+a+1 = I+(a+1) by omega] at next
      exact ih next lt (by omega) (fun z h => after z (by omega))

private theorem advance (tr : ∃ i, Trail H t i (Tree.maskTiles t r q s a n)) :
    ∃ i, Trail H t i q := by
  induction n generalizing a s with
  | zero => exact tr
  | succ n ih =>
    simp only [Tree.maskTiles] at tr
    exact ih (Trail.skip (Trail.skip (Trail.skip (Trail.skip tr))))

theorem sentAt (v : Visit k r p s jobs a b I) (hj : j < tiles k a)
    (tr : ∃ i, Trail H t i (Tree.maskRows t r p s jobs)) :
    Sent H t (I+j) (maskByte k a (64*j+8*ln t)) := by
  induction v with
  | here =>
    simp only [Tree.maskRows] at tr
    refine emits (a := 0) (Trail.skip tr) (by omega) (by omega) ?_
    intro l h tail
    exact reply tail (fun _ rest => freedRows (by omega) (by omega) rest)
  | later eq v ih =>
    simp only [Tree.maskRows,eq] at tr
    exact ih hj (Trail.skip (Trail.skip (Trail.skip (advance (Trail.skip tr)))))

theorem sent (paths : H.Paths) (live : H.runs t ≠ []) (hw : wp t = 9) (hl : ln t < 8)
    (slot : AtTile k H.runs t.1 I r j) :
    Sent H t I (maskByte k r (64*j+8*ln t)) := by
  obtain ⟨p,s,v,hj,rfl⟩ := slot
  exact sentAt v hj (Trail.start paths live hw hl)

end Lachesis.SparseAttention.MaskRole
#print axioms Lachesis.SparseAttention.MaskRole.sent
