import Kernels.FA4SplitContext.CopyPrior
import Kernels.FA4SplitContext.CopyMapPlan

/-! # Extend the input scan's table through the loader's final election -/

namespace Lachesis.FA4SplitContext.W15
open Flow Prepare Front
open Dispatch (Location)

theorem Script.retarget {S : Launches} {t : S.Thread} {c : Call} {p f a : Launched}
    {H : History c S p f a} {K J : Table} {n m : Nat} {es : List (Entry Location)}
    (plan : Script H t K n m es) (site : ∀ j < n, J.site j = K.site j)
    (val : ∀ j < n, J.value j = K.value j) (ok : ∀ xs, J.accepts xs → K.accepts xs) :
    Script H t J n m es := by
  induction plan with
  | nil => exact .nil
  | @step m y xs role rest ih =>
    refine .step ?_ ih
    cases role with
    | plain z q forced => exact .plain z q forced
    | pinned z q forced =>
      exact .pinned z q fun P allow => forced P (ok _ allow)
    | speaks one announce identify =>
      have eq := rest.total
      have lt : m < n := by omega
      refine .speaks one ?_ ?_
      · rw [site _ lt,val _ lt]
        exact announce
      rw [site _ lt,val _ lt]
      exact identify

end Lachesis.FA4SplitContext.W15

namespace Lachesis.FA4SplitContext.Tile.Loader
open Front Flow Prepare Matrix
open W15 (Role Table Script OfferAt)
open Dispatch (Location)
variable {S : Launches} {t : S.Thread} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {b x n m : Nat} {es : List (Entry Location)}
  {u v : List OfferAt} {winner : Fin 32}

def startAt (b : Nat) := 16+(if b=0 then 0 else 1)+2

def agenda (c : FA4SplitContext.Call) (x b : Nat) (offers : List OfferAt) : Table where
  site i := if i < startAt b then (W15.Loader.plan c (some b)).site i
            else ((offers[i-startAt b]?).getD (0,fun _ => 0)).1
  value i := if i < startAt b then (W15.Loader.plan c (some b)).value i
             else ((offers[i-startAt b]?).getD (0,fun _ => 0)).2
  accepts := Received x

theorem begin_plan (F : Frame H) (D : W15.Domains H) (ht : t.1.val = 1) :
    Script H t (agenda c t.2.1.val b (u++v)) (startAt b) 0 (working c p f t b) := by
  refine (W15.Loader.live F D ht).retarget ?_ ?_ (fun _ _ => trivial)
  all_goals intro i hi; simp only [agenda,if_pos (show i < startAt b from hi)]

theorem middle (actions : Tracks H t u es) :
    Script H t (agenda c x b (u++v)) (startAt b+u.length) (startAt b) es := by
  refine actions _ _ ?_
  intro j o get
  have lt := (List.getElem?_eq_some_iff.mp get).1
  simp [agenda,show ¬startAt b+j < startAt b by omega,List.getElem?_append_left lt,get]

theorem last (actions : Tracks H t v es) :
    Script H t (agenda c x b (u++v)) (startAt b+u.length+v.length) (startAt b+u.length) es := by
  refine actions _ _ ?_
  intro j o get
  simp [agenda,show ¬startAt b + u.length + j < startAt b by omega, Nat.add_assoc,
    List.getElem?_append_right (show u.length ≤ u.length + j by omega),get]

end Lachesis.FA4SplitContext.Tile.Loader
#print axioms Lachesis.FA4SplitContext.Tile.Loader.begin_plan
