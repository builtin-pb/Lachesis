import Kernels.FA4SplitContext.W15Loader
import Kernels.FA4SplitContext.MatrixLoop

/-! # Meeting order in the multiply loop

The common list contains the warp's offers. Electing a different lane
changes the list of issued records without changing any of these offers. -/
namespace Lachesis.FA4SplitContext.Tile.Matrix
open Front Flow Prepare
open W15 (Script Role Table OfferAt)
open Dispatch (Location)

variable {S : Launches} {t : S.Thread} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {u v : List OfferAt} {es xs : List (Entry Location)}
  {pc x i b m : Nat} {K : Table} {value : Nat → Nat} {winner : Fin 32}

def Tracks (H : History c S p f a) (t : S.Thread) (u : List OfferAt)
    (es : List (Entry Location)) : Prop :=
  ∀ (K : Table) (m : Nat), (∀ j o, u[j]? = some o →
      K.site (m+j) = o.1 ∧ K.value (m+j) = o.2) →
    Script H t K (m+u.length) m es

theorem Tracks.nil : Tracks H t [] [] := fun _ _ _ => .nil

theorem Tracks.append (A : Tracks H t u es) (B : Tracks H t v xs) :
    Tracks H t (u ++ v) (es ++ xs) := by
  intro K m h
  rw [List.length_append,← Nat.add_assoc]
  refine (A K m ?_).append (B K (m+u.length) ?_)
  · intro j o get
    exact h j o (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp get).1]; exact get)
  intro j o get
  rw [Nat.add_assoc]
  exact h (u.length+j) o (by rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]; exact get)

theorem Tracks.one {y : Entry Location} (mt : y.meets = 1)
    (make : ∀ {K : Table} {m}, K.site m = pc → K.value m = value → Role H t K m y)
    (rest : Tracks H t u es) : Tracks H t ((pc,value)::u) (y::es) := by
  intro K m h
  obtain ⟨s,a⟩ := h 0 _ rfl
  refine .step (make s a) ?_
  rw [mt,List.length_cons,show m+(u.length+1) = m+1+u.length by omega]
  refine rest K _ ?_
  intro j o get
  rw [show m+1+j = m+(j+1) by omega]
  exact h (j+1) o get

theorem Tracks.swap (rest : Tracks H t u es) :
    Tracks H t ((pc,value)::u) (exchange (S.prog.env t) pc value :: es) :=
  .one rfl (fun s a => .shfl s a) rest

theorem Tracks.observe {fp : List Location} {odd : Bool} (rest : Tracks H t u es) :
    Tracks H t u (Tile.observe pc fp odd :: es) :=
  fun K m h => .observe (rest K m h)

theorem Tracks.fence {kind} (rest : Tracks H t u es) :
    Tracks H t u (fenceAt pc kind :: es) :=
  fun K m h => .step W15.Loader.fenceAt (rest K m h)

theorem Tracks.load {fp : List Location} (force : H.Forced t (read pc fp b))
    (rest : Tracks H t u es) : Tracks H t u (read pc fp b :: es) :=
  fun K m h => .load force (rest K m h)

theorem Tracks.mma {z : Mma} {A B : List Location} :
    Tracks H t [] (only (S.prog.env t) winner (multiply pc x z A B)) := by
  unfold only
  split
  · intro _ _ _
    refine .step (.plain rfl ?_ (fun _ _ _ _ _ _ => trivial)) .nil
    rintro _ ⟨_,_,_,_,rfl⟩
    simp
  exact .nil

theorem Tracks.commit :
    Tracks H t [(pc,fun _ => 0)] (give (S.prog.env t) winner pc x b) := by
  refine .swap ?_
  unfold only
  split
  · intro _ _ _
    refine .step (.plain rfl ?_ (fun _ _ _ _ _ _ => trivial)) .nil
    rintro _ ⟨_,rfl⟩
    simp
  exact .nil

theorem Tracks.scores :
    Tracks H t [(pc,fun _ => 0)] (Matrix.scores (S.prog.env t) winner pc x i b) := by
  refine .swap (.fence ?_)
  unfold products
  generalize List.range' 0 12 = l
  induction l with
  | nil => exact .nil
  | cons j l ih =>
    rw [List.flatMap_cons]
    exact Tracks.append (u:=[]) (v:=[]) .mma ih

theorem Tracks.sums {par j : Nat} :
    Tracks H t [(pc,fun _ => 0)] (Matrix.sums (S.prog.env t) winner pc x i b par j) := by
  refine .swap (.fence ?_)
  exact Tracks.append (u:=[]) (v:=[])
    (Tracks.append (u:=[]) (v:=[])
      (Tracks.append (u:=[]) (v:=[])
        (Tracks.append (u:=[]) (v:=[]) .mma .mma) (.observe (.fence .nil))) .mma) .mma

end Lachesis.FA4SplitContext.Tile.Matrix
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Tracks.scores
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Tracks.sums
