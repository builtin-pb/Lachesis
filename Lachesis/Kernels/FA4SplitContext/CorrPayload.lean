import Kernels.FA4SplitContext.CorrGuide
import Kernels.FA4SplitContext.CorrData
import Kernels.FA4SplitContext.CorrTape

/-! # Reading the actual values at record positions -/
namespace Lachesis.FA4SplitContext.Corr.Fix
open Front Flow Prepare Tile
open W15 (OfferAt)
open Dispatch (Location)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {j pc n col addr x tid count off y l r : Nat} {z : State}
  {u : List OfferAt} {es xs : List (Entry Location)}
  {v : Nat → Nat} {P : Combine.Path H t xs z n}

structure Playback (H : History c S p f a) (t : S.Thread) (xs : List (Entry Location)) : Prop where
  numeric : Numeric H
  units : H.Units
  launch : t.1.val = 1
  active : ∀ x ∈ xs, x.Active

theorem Covered.scalar (D : Playback H t xs) (safe : 316 ≤ off)
    (pick : y = readWord (recordAt (H.runs t) j) 0 % 2^32)
    (A : Covered P (j+1) u es) :
    Covered P j u (read pc (shared t.2.1.val off 4) y :: es) := by
  refine .nonmeeting rfl (fun _ => .plain ?_ ?_) A
  · rintro _ ⟨_,rfl⟩; simp
  rintro i _ point hr ⟨v,rfl⟩ vis
  have eq := point.numeric D.active hr (by simp)
  obtain ⟨_,ev⟩ := vis (k:=0) (j:=0) rfl
  obtain ⟨b,small,rfl⟩ := D.numeric.shared D.launch safe ev
  rw [pick,eq]
  change b < 2^32 at small
  simp [Prepare.read,readWord]
  exact (Nat.mod_eq_of_lt small).symm

theorem Covered.twin (D : Playback H t xs) (safe : 316 ≤ off)
    (left : l = readWord (recordAt (H.runs t) j) 0 % 2^64)
    (right : r = readWord (recordAt (H.runs t) j) 1 % 2^64)
    (A : Covered P (j+1) u es) :
    Covered P j u (twins pc (shared t.2.1.val off 8) (shared t.2.1.val (off+8) 8) l r :: es) := by
  refine .nonmeeting rfl (fun _ => .plain ?_ ?_) A
  · rintro _ ⟨_,_,rfl⟩; simp
  rintro i _ point hr ⟨v,w,rfl⟩ vis
  have eq := point.numeric D.active hr (by simp)
  obtain ⟨_,ev⟩ := vis (k:=0) (j:=0) rfl
  obtain ⟨_,ew⟩ := vis (k:=0) (j:=1) rfl
  obtain ⟨b,small,rfl⟩ := D.numeric.shared D.launch safe ev
  obtain ⟨d,short,rfl⟩ := D.numeric.shared D.launch (safe.trans (Nat.le_add_right _ _)) ew
  rw [left,right,eq]
  change b < 2^64 at small
  change d < 2^64 at short
  simp [twins,readWord]
  exact ⟨(Nat.mod_eq_of_lt small).symm,(Nat.mod_eq_of_lt short).symm⟩

theorem Covered.loadCells (D : Playback H t xs)
    (pick : v = readCell (recordAt (H.runs t) j))
    (A : Covered P (j+1) u es) :
    Covered P j ((pc,fun _ => addr)::u)
      (tcRead (S.prog.env t) pc addr (rowCells x tid col count) v :: es) := by
  refine .meeting rfl (fun _ s a => .readTensor s a ?_) A
  intro i r point hr shape vis ag
  have eq := point.numeric D.active hr (Entry.Active.readTensor shape)
  have data := read_tensor_words D.numeric D.units hr shape vis ag
  rw [pick,eq]
  exact data

theorem Covered.storeCells {fp} (A : Covered P (j+1) u es) :
    Covered P j ((pc,fun _ => addr)::u)
      (rescaled (S.prog.env t) pc addr fp v y :: es) := by
  refine .meeting rfl (fun _ s a => .tensor .tcSt s a ?_ ?_) A
  · rintro _ ⟨_,_,h⟩
    exact ⟨_,_,h⟩
  exact fun _ _ _ _ _ _ got => ⟨got,fun _ _ => trivial⟩

theorem Covered.store4 {fp allow} (A : Covered P (j+1) u es) :
    Covered P j u (write4 pc fp allow :: es) := by
  refine .nonmeeting rfl (fun _ => .plain ?_ (fun _ _ _ _ _ _ => trivial)) A
  rintro _ ⟨_,_,rfl⟩
  simp

theorem Covered.store2 {left right} (A : Covered P (j+1) u es) :
    Covered P j u (pairOut pc left right l r :: es) := by
  refine .nonmeeting rfl (fun _ => .plain ?_ (fun _ _ _ _ _ _ => trivial)) A
  rintro _ rfl
  simp

theorem Covered.store1 {fp allow} (A : Covered P (j+1) u es) :
    Covered P j u (Combine.store pc fp allow :: es) := by
  refine .nonmeeting rfl (fun _ => .plain ?_ (fun _ _ _ _ _ _ => trivial)) A
  rintro _ ⟨_,_,rfl⟩
  simp

end Lachesis.FA4SplitContext.Corr.Fix

#print axioms Lachesis.FA4SplitContext.Corr.Fix.Covered.loadCells
