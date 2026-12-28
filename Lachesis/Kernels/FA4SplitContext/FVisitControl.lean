import Kernels.FA4SplitContext.FBranch

/-! # Control transfers between mailbox visits

One lane can enter several dispatch tests. Once it has given back
a slot it can no longer reach a parity initialization. In particular,
warps 12–14 skip softmax at PC 2164 and then skip correction at 3320.
-/
namespace Lachesis.FA4SplitContext.Tile.Visit
open Front Flow Combine.Control
open Dispatch (Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {s z : State} {r : Record} {n : Nat}

def first := [358,1303,2152,3308,5299]
def last := [362,1306,2156,3312,5303]
def toggle := [363,1316,2157,3313,5304]

def phase (pc : Nat) : Nat :=
  if [359,1304,2153,3309,5300].contains pc then 1
  else if [360,361,362,1305,1306,2154,2155,2156,3310,3311,3312,5301,5302,5303].contains pc
    then 2 else 0

def delay (pc : Nat) :=
  toggle.contains pc || (Nat.ble 1307 pc && Nat.ble pc 1315)

def region (pc : Nat) : Nat :=
  if Nat.blt pc 188 then 0
  else if Nat.blt pc 358 then 1
  else if Nat.blt pc 366 then 2
  else if Nat.blt pc 977 then 1
  else if Nat.blt pc 1360 then 2
  else if Nat.blt pc 1577 then 1
  else if Nat.blt pc 2163 then 2
  else if Nat.blt pc 2165 then 3
  else if Nat.blt pc 2375 then 7
  else if Nat.blt pc 3318 then 4
  else if Nat.blt pc 3321 then 5
  else if Nat.blt pc 3510 then 0
  else 6

def allowed (w : Nat) (used : Bool) : Nat → Bool
  | 0 => !used
  | 1 => Nat.ble 12 w && !used
  | 2 => Nat.ble 12 w
  | 3 => Nat.ble 12 w || !used
  | 4 => Nat.blt w 8
  | 5 => !Nat.beq (w/4) 2 || !used
  | 7 => Nat.blt w 8 && !used
  | _ => true

def sameOrExit (pc q : Nat) :=
  Nat.beq q 5311 || (!last.contains pc && Nat.beq (region pc) (region q))

noncomputable def transition (pc : Nat) : Bool :=
  let l := lineAt pc
  (targets pc 5311 l.2).all (sameOrExit pc) ||
  (List.range 16).all (fun w => (edges w pc l).all fun q =>
    [false,true].all fun used => !allowed w used (region pc) ||
      allowed w (last.contains pc || used) (region q))

def change (pc q : Nat) :=
  if first.contains pc then Nat.beq (phase pc) 0 && Nat.beq (phase q) 1
  else if last.contains pc then Nat.beq (phase pc) 2 && Nat.beq (phase q) 0
  else (Nat.beq (phase pc) 0 && Nat.beq (phase q) 0) ||
    (Nat.blt 0 (phase pc) && Nat.blt 0 (phase q) && Nat.ble (phase q) (phase pc+1))

def parityStep (pc q : Nat) :=
  Nat.beq q 5311 ||
    (change pc q && ((!last.contains pc || !delay pc) &&
      (delay q == (last.contains pc || delay pc && !toggle.contains pc))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 11800000 in
theorem phaseSteps : (List.range 5309).all (fun pc =>
    (targets pc 5311 (lineAt pc).2).all (parityStep pc)) = true := by decide +kernel

theorem motion (H : History c S p f a) (ht : t.1.val = 1)
    (step : Next (S.prog.env t) s r z) (le : s.pc < 5309) (lt : z.pc < 5309) :
    change s.pc z.pc ∧ (last.contains s.pc → delay s.pc = false) ∧
    delay z.pc = (last.contains s.pc || delay s.pc && !toggle.contains s.pc) := by
  have cert := List.all_eq_true.mp (List.all_eq_true.mp phaseSteps s.pc
    (List.mem_range.mpr le)) _ (decoded_step H ht step).2.2.1
  simp only [parityStep,Nat.beq_eq,Bool.or_eq_true,Bool.and_eq_true,
    Bool.not_eq_true',beq_iff_eq] at cert
  rcases cert with h|⟨one,h,two⟩
  · omega
  exact ⟨one,fun t => h.resolve_left (by rw [t]; decide),two⟩

end Lachesis.FA4SplitContext.Tile.Visit
