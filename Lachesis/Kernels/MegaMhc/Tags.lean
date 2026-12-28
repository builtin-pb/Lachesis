import Kernels.MegaMhc.Legs0
import Kernels.MegaMhc.Legs1
import Kernels.MegaMhc.Legs2
import Kernels.MegaMhc.Legs2a
import Kernels.MegaMhc.Legs2b
import Kernels.MegaMhc.Legs4
import Kernels.MegaMhc.Legs5
import Kernels.MegaMhc.LegsA
import Kernels.MegaMhc.LegsA0
import Kernels.MegaMhc.LegsA1
import Kernels.MegaMhc.LegsB
import Kernels.MegaMhc.LegsB0
import Kernels.MegaMhc.LegsB1
import Kernels.MegaMhc.LegsM
import Kernels.MegaMhc.LegsN0
import Kernels.MegaMhc.LegsN1
import Kernels.MegaMhc.LegsN2
import Kernels.MegaMhc.Route

/-! # The recorded legs by name

`el` says that the lane is the elected one, `q` is the split's number among its block's by its last two bits (or one), `k` the hidden block in it, `last` that no split follows. -/

namespace Lachesis.MegaMhc
open Front Flow

inductive Tag
  | wait
  /-- The first lines, of warp `w`, 4 standing for the later ones too. -/
  | first (w : Nat) (el : Bool)
  /-- The four parts of prepare: whether the thread sets out a count, and how many groups it registers. -/
  | mix (on : Bool)
  | mixR (c : Nat)
  | norm (on : Bool)
  | normR (c : Nat)
  /-- From prepare to the loop of role `r`: warp 0, 1, 2, 3, 12 on, 4 on, 8 on, 16 on, 20 on. The variant 0 has work. -/
  | go (r v : Nat)
  | res (q : Nat) (last : Bool)
  | fn (last : Bool)
  | mulP (q : Nat)
  | mulK (el : Bool) (q k : Nat)
  | mulE (el : Bool) (q : Nat) (last : Bool)
  | coef (el last : Bool) (q : Nat)
  /-- `h`: a lane from 16 on. -/
  | drain (w12 el : Bool) (q : Nat) (h last : Bool)
  | postP (g : Nat) (el : Bool) (q : Nat)
  | postK (g : Nat) (el : Bool) (q k : Nat)
  /-- `h`: a lane that stores no sum. -/
  | postE (g : Nat) (el : Bool) (q : Nat) (h last : Bool)
  | postOut (g : Nat)
  /-- A token of Mix, of lane class `c`, with one weighing or more. -/
  | tok (c : Nat) (one : Bool)
  | pass (last : Bool)
  | tokE (h last : Bool)
  | out
  | out3
  /-- Norm's gate: no task, or some. -/
  | outN
  | goN
  /-- A ticket with a task: its part of the hidden size, and the lane class with the pair's rows. -/
  | tick (p c : Nat)
  | tickEnd (first : Bool)
  | fin
  | exit
  deriving DecidableEq, Repr

namespace Tag
/-- The one of a list that a number says. -/
def pick {α : Type} (d : α) : Nat → List α → α
  | 0, a :: _ => a
  | n + 1, _ :: l => pick d n l
  | _, [] => d
def two {α : Type} (b : Bool) (x y : α) : α := match b with | true => x | false => y

noncomputable def log : Tag → Log
  | .wait => legWait
  | .first w el => pick default w [two el leg0e leg0n, two el leg1e leg1n, two el leg2e leg2n, leg3, leg4]
  | .mix on => two on legMix1 legMix0
  | .mixR c => pick default c [legMixR0, legMixR1, legMixR2, legMixR3]
  | .norm on => two on legNorm1 legNorm0
  | .normR c => pick default c [legNormR0, legNormR1, legNormR2, legNormR3, legNormR4]
  | .go r v => pick default v (pick [] r [[leg0Go, leg0Ne, leg0Nn], [leg1Go, leg1Ne, leg1Nn], [leg2Go, leg2N], [leg3Goe, leg3Gon, leg3N], [leg4Go, leg4N], [legAGo, legANo], [legBGo, legBNo], [legMGo, legMN], [legNGo]])
  | .res q last => two last (pick default q [leg0L0, leg0L1]) (pick default q [leg0Q0, leg0Q1])
  | .fn last => two last leg1L leg1Q
  | .mulP q => pick default q [leg2P0, leg2P1, leg2P2, leg2P3]
  | .mulK el q k => two el (pick default k (pick [] q [[leg2KE00, leg2KE01, leg2KE02, leg2KE03], [leg2KE10, leg2KE11, leg2KE12, leg2KE13]])) (pick default k (pick [] q [[leg2KN00, leg2KN01, leg2KN02, leg2KN03], [leg2KN10, leg2KN11, leg2KN12, leg2KN13]]))
  | .mulE el q last => two el (pick default q (two last [leg2EE0L, leg2EE1L, leg2EE2L, leg2EE3L] [leg2EE0, leg2EE1, leg2EE2, leg2EE3])) (pick default q (two last [leg2EN0L, leg2EN1L, leg2EN2L, leg2EN3L] [leg2EN0, leg2EN1, leg2EN2, leg2EN3]))
  | .coef el last q => pick default q (two el (two last [leg3F0, leg3F1, leg3F2, leg3F3] [leg3E0, leg3E1, leg3E2, leg3E3]) (two last [leg3M0, leg3M1, leg3M2, leg3M3] [leg3N0, leg3N1, leg3N2, leg3N3]))
  | .drain w12 el q h last => pick default q (two w12 (two el (two h (two last [leg4E0hL, leg4E1hL, leg4E2hL, leg4E3hL] [leg4E0h, leg4E1h, leg4E2h, leg4E3h]) (two last [leg4E0L, leg4E1L, leg4E2L, leg4E3L] [leg4E0, leg4E1, leg4E2, leg4E3])) (two h (two last [leg4N0hL, leg4N1hL, leg4N2hL, leg4N3hL] [leg4N0h, leg4N1h, leg4N2h, leg4N3h]) (two last [leg4N0L, leg4N1L, leg4N2L, leg4N3L] [leg4N0, leg4N1, leg4N2, leg4N3]))) (two el (two h (two last [leg5E0hL, leg5E1hL, leg5E2hL, leg5E3hL] [leg5E0h, leg5E1h, leg5E2h, leg5E3h]) (two last [leg5E0L, leg5E1L, leg5E2L, leg5E3L] [leg5E0, leg5E1, leg5E2, leg5E3])) (two h (two last [leg5N0hL, leg5N1hL, leg5N2hL, leg5N3hL] [leg5N0h, leg5N1h, leg5N2h, leg5N3h]) (two last [leg5N0L, leg5N1L, leg5N2L, leg5N3L] [leg5N0, leg5N1, leg5N2, leg5N3]))))
  | .postP g el q => pick default q (pick [] g [two el [legAPE0, legAPE1, legAPE2, legAPE3] [legAPN0, legAPN1, legAPN2, legAPN3], two el [legBPE0, legBPE1, legBPE2, legBPE3] [legBPN0, legBPN1, legBPN2, legBPN3]])
  | .postK g el q k => pick default k (pick [] q (pick [] g [two el [[legAKE00, legAKE01, legAKE02, legAKE03], [legAKE10, legAKE11, legAKE12, legAKE13]] [[legAKN00, legAKN01, legAKN02, legAKN03], [legAKN10, legAKN11, legAKN12, legAKN13]], two el [[legBKE00, legBKE01, legBKE02, legBKE03], [legBKE10, legBKE11, legBKE12, legBKE13]] [[legBKN00, legBKN01, legBKN02, legBKN03], [legBKN10, legBKN11, legBKN12, legBKN13]]]))
  | .postE g el q h last => pick default q (pick [] g [two el (two h (two last [legAEE0hL, legAEE1hL, legAEE2hL, legAEE3hL] [legAEE0h, legAEE1h, legAEE2h, legAEE3h]) (two last [legAEE0L, legAEE1L, legAEE2L, legAEE3L] [legAEE0, legAEE1, legAEE2, legAEE3])) (two h (two last [legAEN0hL, legAEN1hL, legAEN2hL, legAEN3hL] [legAEN0h, legAEN1h, legAEN2h, legAEN3h]) (two last [legAEN0L, legAEN1L, legAEN2L, legAEN3L] [legAEN0, legAEN1, legAEN2, legAEN3])), two el (two h (two last [legBEE0hL, legBEE1hL, legBEE2hL, legBEE3hL] [legBEE0h, legBEE1h, legBEE2h, legBEE3h]) (two last [legBEE0L, legBEE1L, legBEE2L, legBEE3L] [legBEE0, legBEE1, legBEE2, legBEE3])) (two h (two last [legBEN0hL, legBEN1hL, legBEN2hL, legBEN3hL] [legBEN0h, legBEN1h, legBEN2h, legBEN3h]) (two last [legBEN0L, legBEN1L, legBEN2L, legBEN3L] [legBEN0, legBEN1, legBEN2, legBEN3]))])
  | .postOut g => pick default g [legAOut, legBOut]
  | .tok c one => two one (pick default c [legMB01, legMB11, legMB21, legMB31, legMB41]) (pick default c [legMB0, legMB1, legMB2, legMB3, legMB4])
  | .pass last => two last legMPL legMP
  | .tokE h last => two h (two last legMEhL legMEh) (two last legMEL legME)
  | .out => legOut
  | .out3 => legOut3
  | .outN => legOutN
  | .goN => legGoN
  | .tick p c => pick default c (pick [] p [[legNB00two, legNB00one, legNB01two, legNB01one, legNB0two], [legNB10two, legNB10one, legNB11two, legNB11one, legNB1two], [legNB20two, legNB20one, legNB21two, legNB21one, legNB2two]])
  | .tickEnd z => two z legN0 legN1
  | .fin => legEnd
  | .exit => legExit

def head : Tag → List (Nat × Term)
  | wait => entry
  | first _ _ => entry
  | mix _ | mixR _ | norm _ => ready
  | normR _ => ready4
  | go .. => carry 2
  | res q _ => head0 q
  | fn _ => head1
  | mulP q => head2 q
  | mulK _ q k => head2k q k
  | mulE _ q _ => head2e q
  | coef _ _ q => head3 q
  | drain _ _ q _ _ => head4 q
  | postP g _ q => headP g q
  | postK g _ q k => headPk g q k
  | postE g _ q _ _ => headPe g q
  | postOut _ => carry 9
  | tok .. => headM
  | pass _ => headMp
  | tokE .. => headMe
  | out | outN | goN | fin => headT
  | out3 => headT3
  | tick .. | tickEnd _ => headN
  | exit => []

def pc : Tag → Nat
  | wait => 4186 | first _ _ => 0
  | mix _ => 192 | mixR _ => 266 | norm _ => 328 | normR _ => 402
  | go .. => 462
  | res .. => 1293 | fn _ => 1353
  | mulP _ => 483 | mulK .. => 495 | mulE .. => 1257
  | coef .. => 1469 | drain .. => 3571
  | postP g .. => 1649 + 961 * g
  | postK g .. => 1776 + 961 * g
  | postE g .. => 2531 + 963 * g
  | postOut g => 2592 + 963 * g
  | tok .. => 3734 | pass _ => 3856 | tokE .. => 3873
  | out | out3 | outN | goN => 3886
  | tick .. | tickEnd _ => 3907
  | fin => 4179 | exit => 4184

def free : Tag → List Nat
  | postK g .. => freeP g
  | postE g .. => sums.map (· + 945 * g)
  | pass _ | tokE .. => freeM
  | _ => []

private def bools : List Bool := [true, false]
def all : List Tag :=
  [wait, go 8 0, out, out3, outN, goN, fin, exit] ++ (List.range 5).flatMap (fun w => bools.map (first w)) ++ bools.map mix ++ (List.range 4).map mixR ++ bools.map norm ++ (List.range 5).map normR ++
  [0, 1, 3].flatMap (fun r => (List.range 3).map (go r)) ++ [2, 4, 5, 6, 7].flatMap (fun r => (List.range 2).map (go r)) ++
  (List.range 2).flatMap (fun q => bools.map (res q)) ++ bools.map fn ++ (List.range 4).map mulP ++
  bools.flatMap (fun e => (List.range 2).flatMap fun q => (List.range 4).map (mulK e q)) ++ bools.flatMap (fun e => (List.range 4).flatMap fun q => bools.map (mulE e q)) ++
  bools.flatMap (fun e => bools.flatMap fun l => (List.range 4).map (coef e l)) ++ bools.flatMap (fun a => bools.flatMap fun e => (List.range 4).flatMap fun q => bools.flatMap fun h => bools.map (drain a e q h)) ++
  (List.range 2).flatMap (fun g => bools.flatMap fun e => (List.range 4).map (postP g e)) ++ (List.range 2).flatMap (fun g => bools.flatMap fun e => (List.range 2).flatMap fun q => (List.range 4).map (postK g e q)) ++
  (List.range 2).flatMap (fun g => bools.flatMap fun e => (List.range 4).flatMap fun q => bools.flatMap fun h => bools.map (postE g e q h)) ++ (List.range 2).map postOut ++
  (List.range 5).flatMap (fun c => bools.map (tok c)) ++ bools.map pass ++ bools.flatMap (fun h => bools.map (tokE h)) ++ (List.range 3).flatMap (fun p => (List.range 5).map (tick p)) ++ bools.map tickEnd

/-- What is checked of the walk of each. -/
def walked (t : Tag) : Prop := ∃ cfg f, walk cfg lines f 0 t.pc (.ofList t.head) = some t.log

end Tag
end Lachesis.MegaMhc
