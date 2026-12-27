import Kernels.GatedDelta.TruthDefs

/-! # Where the lanes of a warp are together, checked

The tables say which lines and which numbers the lanes of a warp share. The kernel checks them line by line. -/

namespace Lachesis.GatedDelta
open Front Flow Warp

set_option maxRecDepth 100000

/-- The loads of the handle and of the host's lists. -/
def infoLoads : List Nat := [367, 2148, 3896, 4608, 541, 542, 2227, 2228, 2243, 3747, 3923, 3924, 4644, 4645, 5395, 5396]

/-- `n` parameter elements of `w` bytes from address `a` on. -/
def parFits (a w n : Nat) : Bool := Nat.ble 262144 a && (match parSizes[a / 262144 - 1]? with
  | some (size, al) => Nat.ble (a % 262144 + w * n) size && Nat.blt 0 (w * n) && Nat.beq (a % 262144 % (w * n)) 0 && Nat.beq (al % (w * n)) 0 &&
      Nat.beq (262144 * (a / 262144) % (w * n)) 0
  | none => false)

/-- The lines whose shared numbers come from elsewhere: loads, answers of the warp, and two of a lane's number. -/
def told (p : Nat) (i : Instr Nat) : Bool := match i with
  | .ld .weak (.sp .param) w ds (.imm a) => decide ds.Nodup && parFits a w ds.length
  | .ld .. => infoLoads.contains p
  | .shfl .idx _ q _ (.imm _) (.imm 31) _ => !shared q
  | .elect _ q _ => !shared q
  | .alu .. => Nat.beq p 71 || Nat.beq p 2166
  | _ => false

/-- The way from `j`, where the lanes meet again, to `q`. -/
def into (j q : Nat) : Bool := bif together q then Nat.beq q j else Nat.beq (joinAt q) j

def leaves : Instr Nat → Bool
  | .bra _ => true
  | _ => false

noncomputable def pairOk (p : Nat) : Bool :=
  let (g, i) := line p
  bif together p then
    (told p i || ((Instr.dsts i).all fun d => !shared d) ||
      ((match i with | .alu o _ _ => detOp o | .unpack .. => true | _ => false) && (regsOf i.srcs).all shared)) &&
    (match i.mask with | none => true | some (.imm n) => Nat.beq n 4294967295 && plain i | _ => false) &&
    (match g with | none => true | some (c, _) => shared c || (succs p g i).all (into (joinAt p)))
  else i.mask.isNone && !i.holds && ((Instr.dsts i).all fun d => !shared d) && (succs p g i).all (into (joinAt p))

theorem pairs0 : (List.range' 0 2000).all pairOk = true := by decide +kernel
theorem pairs1 : (List.range' 2000 2000).all pairOk = true := by decide +kernel
theorem pairs2 : (List.range' 4000 2000).all pairOk = true := by decide +kernel
theorem pairs3 : (List.range' 6000 1598).all pairOk = true := by decide +kernel

theorem pair_ok {p : Nat} (hp : p < Site.length) : pairOk p = true := by
  refine pieces (n := 2000) (k := 4) (m := Site.length) (by decide) (fun j hj => ?_) (by decide) hp
  interval_cases j
  exacts [pairs0, pairs1, pairs2, pairs3]

end Lachesis.GatedDelta
