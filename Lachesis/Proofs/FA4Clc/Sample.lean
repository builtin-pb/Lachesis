import Proofs.FA4Clc.Host

/-!
# Three launches of the causal kernel

The four maps, allocation and LSE layout are the same as in the static
kernel's examples. Only the scheduler slots and the grid change. The
second launch exercises a short section, the third a causal mask covering
every key in three of its query blocks.
-/

namespace Lachesis.FA4Clc

open Lachesis.Front
open FA4 (Host arg)

def launch (sq sk nh nb w : Nat) : KLaunch :=
  grouped (Host.packed 1 sq sk nh nb) w sk

/-- The captured lengths, two heads and one batch. -/
def one : KLaunch := launch 512 768 2 1 2

/-- One full section and one short section. -/
def two : KLaunch := launch 1024 1024 1 3 2

/-- Queries longer than keys. -/
def three : KLaunch := launch 1024 256 1 1 1

theorem shapes : (one.grid, tiles one, two.grid, tiles two, arg two 22 0 4, arg two 26 0 4) =
    ((2, 2, 1), 4, (4, 1, 3), 12, 8, 1) ∧ (three.grid, tiles three) = ((4, 1, 1), 4) := by decide

/-- The launch's response decoder accepts success naming the CTA at (1, 0, 0). -/
theorem cancels_other {d : KDecoded} (hd : decodeKernelText text = .ok d) :
    (one.prog d).answer (2 ^ 64 + 1) = some (some 1) := by
  simp only [KLaunch.prog,KLaunch.clusters]
  decide

theorem key_blocks : (List.range (blocks one)).map (keyBlocks one) = [4, 6] ∧
    (List.range (blocks two)).map (keyBlocks two) = [2, 4, 6, 8] ∧
    (List.range (blocks three)).map (keyBlocks three) = [-4, -2, 0, 2] := by decide

variable {d : KDecoded}

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem contract_sat (hd : decodeKernelText text = .ok d) :
    Contract one d ∧ Contract two d ∧ Contract three d := by
  refine ⟨grouped_contract (x:=Host.packed 1 512 768 2 1) (w:=2) hd ?_ le_rfl (by decide)
      (by decide) (by decide) (by decide),
    grouped_contract (x:=Host.packed 1 1024 1024 1 3) (w:=2) hd ?_ le_rfl (by decide)
      (by decide) (by decide) (by decide),
    grouped_contract (x:=Host.packed 1 1024 256 1 1) (w:=1) hd ?_ le_rfl (by decide)
      (by decide) (by decide) (by decide)⟩
  all_goals
    constructor
    case descriptors => decide +kernel
    all_goals first | decide | simp [KLaunch.Written, KLaunch.Buffer, Front.Apart,
      FA4.launch, Host.packed, Host.view, Host.Row, FA4.Out.elemAddr, FA4.mapRows, Host.lseVector, FA4.tensor,
      sharedGeneric, localGeneric]
    all_goals (repeat' first | apply And.intro | intro) <;> omega

#print axioms shapes
#print axioms cancels_other
#print axioms key_blocks
#print axioms contract_sat

end Lachesis.FA4Clc
