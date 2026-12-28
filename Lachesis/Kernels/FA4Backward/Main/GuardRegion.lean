import Kernels.FA4Backward.Main.LoadReadVisit

/-! # No loader operand reaches the dQ staging area -/

namespace Lachesis.Backward.Main.Guard
open Front Setup Exec Script
open FA4Causal (sm sm_eq)

set_option maxRecDepth 12000
set_option maxHeartbeats 1100000

variable {S : Launches} {D : Setup S} {t u : S.Thread} {H : History S}
  {pos : S.Thread → Nat → Nat} {e y o v w a q z : H.E} {i j k n m c d p r : Nat}
  {x : Ev Place} {l : Place}

variable {r' : Record} {st : List (Lachesis.Access Place Nat .unit)}
  {b : Lachesis.Access Place Nat .unit} {z' : Loc}
local notation "I" => ids S.Thread (Nat × Nat) (Nat × Nat) Place S.host

open Load

theorem region (all : S.prog.Executes H.runs H.X) (visit : Load.Visit D H pos c p e)
    (hi : H.X.In e (some 1,sm c p)) : TileByte p ∨ StatsByte p := by
  cases visit with
  | tile w => exact .inl ((w.contains all hi).2.region w.split)
  | operand b => exact .inl (b.span.region b.split)
  | store w => exact .inl (w.bay hi).1.region
  | bulk w => exact .inl (w.bay hi).region
  | fill w => exact .inr (w.region all hi).2.2.2
  | use w => exact .inr (w.region hi).2.2.2

theorem below_query {a : Act} (all : S.prog.Executes H.runs H.X) (ht : Active D t)
    (site : Load.Site D t j a) (hr : (H.runs t)[pos t j]? = some r')
    (hs : shape t a m r') (atI : AtIssue H t (pos t j) e) (hi : H.X.In e (some 1,sm c p)) :
    p < 215040 := by
  by_contra large
  have hp : TileByte p ∨ StatsByte p :=
    region all (site.visit all ht hr hs atI (.inr (by omega)) hi) hi
  unfold TileByte StatsByte at hp
  omega

end Lachesis.Backward.Main.Guard
#print axioms Lachesis.Backward.Main.Guard.below_query
