import Kernels.FA4Backward.Main.PulseIssuer

/-! # Input rendezvous for dQ

The steady turn tests +152 before S, then +96 and +352 after
the next dP. The drain tests all three after the last dK. -/

namespace Lachesis.Backward.Main.Pulse
open Front Setup Exec Load

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

variable {S : Launches} {D : Setup S} {t u : S.Thread} {H : History S}
  {pos : S.Thread → Nat → Nat} {a e q : H.E} {w : Word} {i j n m c p k r : Nat}

open Main.Issuer Main.Bundle Load.Feed

theorem mid96 (D : Setup S) (t : S.Thread) (i : Nat) :
    (turn D t i)[(a1114 D t i).length + steady96 D t]? = some (poll t 96 (i+1)) := by
  unfold turn
  apply prior_get
  apply follow_get
  unfold a1208
  iterate 6 apply prior_get
  rw [show steady96 D t =
    ([waitAt t 16 ((i+1)%2)] ++ [after] ++ a1210 D t ++ report D t 1155 80).length by
      simp only [steady96,List.length_append]; rfl]
  rw [List.getElem?_append_right le_rfl,Nat.sub_self,List.getElem?_cons_zero]
  simp only [waitAt,consume_parity]
  rfl

theorem mid352 (D : Setup S) (t : S.Thread) (i : Nat) :
    (turn D t i)[(a1114 D t i).length + steady96 D t + 1]? =
      some (poll t 352 (i+1)) := by
  rw [Nat.add_assoc]
  unfold turn
  apply prior_get
  apply follow_get
  unfold a1208
  iterate 5 apply prior_get
  rw [show steady96 D t + 1 =
    ([waitAt t 16 ((i+1)%2)] ++ [after] ++ a1210 D t ++ report D t 1155 80 ++
      [waitAt t 96 (i%2)]).length by simp only [steady96,List.length_append]; rfl]
  rw [List.getElem?_append_right le_rfl,Nat.sub_self,List.getElem?_cons_zero]
  simp only [waitAt,consume_parity]
  rfl

theorem end96 (D : Setup S) (t : S.Thread) (i : Nat) :
    (a1446 D t i)[tail96 D t i]? = some (poll t 96 (i+1)) := by
  unfold a1446
  iterate 8 apply prior_get
  rw [show tail96 D t i =
    (report D t 1333 112 ++ [waitAt t 304 (i%2)] ++ [waitAt t 88 (i%2)] ++ [after] ++
      aK D t 1341 (acc i) ++ report D t 1376 312 ++ report D t 1381 120).length by
        simp only [tail96,List.length_append]; rfl]
  rw [List.getElem?_append_right le_rfl,Nat.sub_self,List.getElem?_cons_zero]
  simp only [waitAt,consume_parity]
  rfl

theorem end352 (D : Setup S) (t : S.Thread) (i : Nat) :
    (a1446 D t i)[tail96 D t i+1]? = some (poll t 352 (i+1)) := by
  unfold a1446
  iterate 7 apply prior_get
  rw [show tail96 D t i+1 =
    (report D t 1333 112 ++ [waitAt t 304 (i%2)] ++ [waitAt t 88 (i%2)] ++ [after] ++
      aK D t 1341 (acc i) ++ report D t 1376 312 ++ report D t 1381 120 ++
      [waitAt t 96 (i%2)]).length by
        simp only [tail96,List.length_append]; rfl]
  rw [List.getElem?_append_right le_rfl,Nat.sub_self,List.getElem?_cons_zero]
  simp only [waitAt,consume_parity]
  rfl

theorem end152 (D : Setup S) (t : S.Thread) (i : Nat) :
    (a1446 D t i)[tail96 D t i+2]? = some (poll t 152 i) := by
  unfold a1446
  iterate 6 apply prior_get
  rw [show tail96 D t i+2 =
    (report D t 1333 112 ++ [waitAt t 304 (i%2)] ++ [waitAt t 88 (i%2)] ++ [after] ++
      aK D t 1341 (acc i) ++ report D t 1376 312 ++ report D t 1381 120 ++
      [waitAt t 96 (i%2)] ++ [waitAt t 352 (i%2)]).length by
        simp only [tail96,List.length_append]; rfl]
  rw [List.getElem?_append_right le_rfl,Nat.sub_self,List.getElem?_cons_zero]
  simp only [waitAt,produce_parity]
  rfl

theorem dq_polls (hi : i < work D t) :
    ((mmaBook D t).turn (i+1))[wait96 D t i]? = some (poll t 96 (i+1)) ∧
    ((mmaBook D t).turn (i+1))[wait96 D t i+1]? = some (poll t 352 (i+1)) ∧
    ((mmaBook D t).turn (i+1))[wait152 D t i]? = some (poll t 152 i) := by
  by_cases h : i < work D t-1
  · simp only [mmaBook,Book.sandwich,wait96,wait152,ite_eq_left h]
    refine ⟨mid96 ..,mid352 ..,?_⟩
    simp only [turn,a1114,waitAt,produce_parity]
    rfl
  simp only [mmaBook,Book.sandwich,wait96,wait152,ite_eq_right h,show work D t-1 = i by omega,
    lt_self_iff_false,↓reduceIte]
  exact ⟨end96 ..,end352 ..,end152 ..⟩

end Lachesis.Backward.Main.Pulse
#print axioms Lachesis.Backward.Main.Pulse.dq_polls
