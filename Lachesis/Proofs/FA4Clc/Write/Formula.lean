import Proofs.Kit.Barriers.Asserts.Intervals
import Proofs.FA4Clc.Steer.Control
import Proofs.Kit.Barriers.Dispatch.Mailbox
import Proofs.FA4.Flow.Variables

/-! # Tile decoder and write operands of causal attention -/

namespace Lachesis.FA4Clc.Proof.Out

open Flow Flow.Barriers Flow.Barriers.Walk Term

def partXY := ternary (.madLo 32) (param 15) (.var 3) (.var 2)
def linear := ternary (.madLo 32) partXY (param 14) (.var 1)

def divide (flip : Bool) (i : Nat) (x : Term) :=
  FA4.divide flip x (param i 4) (param i 8 0 1) (param i 8 1 1)

def select (n := 0) (j := 0) (k := 4) :=
  ternary .selp (param 20 n j k) (param 24 n j k) (lower (.var 9) (param 26))

def decoder : Rules :=
  [(ternary (.madLo 32) (.var 3) (param 15) (.var 2),partXY),
   (divide true 22 linear,.var 9),(divide false 22 linear,.var 9),
   (FA4.remainder linear (.var 9) (param 22),.var 10),
   (FA4.divide true (.var 10) (select 4) (select 8 0 1) (select 8 1 1),.var 11),
   (FA4.remainder (.var 10) (.var 11) (select 0),.var 12),
   (ternary (.madLo 32) (.var 9) (param 17) (.var 12),.var 13),
   (divide false 18 (.var 13),.var 8),
   (FA4.remainder (.var 13) (.var 8) (param 18),.var 7),
   (add (param 14) (unary (.not 32) (.var 11)),.var 6)]

def input (kind : Option Bool) : InputsAt :=
  let news : Rules := match kind with
    | none => []
    | some b => [(success,bit b),(Term.part pack 0 32,.var 1),
      (Term.part pack 32 16,.var 2),(Term.part pack 48 16,.var 3)]
  ⟨parameter,fun _ => some (.var 4,.var 5),if kind == some false then [(success,bit false)] else news ++ decoder⟩

def sources : Instr Nat → Option (List (Src Nat))
  | .st .weak (.sp .global) 4 addr [_] => some [addr]
  | .cpBulk (.sp .global) (.sp .shared) dst src (.tile [cs]) none none false => some (dst::src::cs)
  | _ => none

def control (pc : Nat) :=
  directed routes pc && !([316,333,693,1351,5250,6652].contains pc)

def half (k u : Nat) :=
  Term.lit (Front.paramGeneric + 2359296)::Term.lit (4096+32768*k+16384*u)::FA4.Cut.oTerms k u

def assertion (t : Nat) (win : Bool) (tag : Option Bool) (pc : Nat) (i : Instr Nat)
    (zeros args : List Term) : Bool :=
  tag != some false &&
  match i with
  | .st .. =>
    256 ≤ t && t < 384 && [0,1].any fun k =>
      pc == 6592+10*k && zeros.contains (FA4.Cut.skipRow k (t%128)) && args == [FA4.Cut.lseTerm k (t%128)]
  | _ =>
    t/32 == 13 && win &&
      [(249,0,0),(252,0,1),(257,1,0),(259,1,1)].any fun (j,k,u) => pc == j && args == half k u

def spec (t : Nat) (win : Bool) : Intervals (Option Bool) :=
  ⟨none,fun i => Mailbox.reader (none,i),[some true,some false],(1024 ≤ ·),input,sources,assertion t win⟩

end Lachesis.FA4Clc.Proof.Out
