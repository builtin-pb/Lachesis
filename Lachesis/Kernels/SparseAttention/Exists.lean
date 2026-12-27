import Kernels.SparseAttention.Contract
import Proofs.Exist.Ended

/-! # A safe sparse prefill has a complete execution

The counts at the eight register-counted barriers are fixed moves of 64 or 128.
The four map addresses are offsets into the second parameter. These two facts
let the serial construction choose failure at every cancellation request. -/

namespace Lachesis.SparseAttention
open Front Exist.PlacedMaps

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

private theorem barriers : Front.checks text.program = true := by decide +kernel

/-- Follow the address registers of the tensor copies back to their constants.
`mapsAt` checks every writer of each register found this way. -/
private def mapRegs : List (Nat × Nat) := by_elab
  let .ok d := decodeKernelText text | throwError "cannot decode"
  let need := d.body.foldr (fun (_,i) ks =>
    match i with
    | .cpBulk _ sw dst src .. => (if sw = .sp .global then src else dst).reg?.toList ++ ks
    | .alu _ r xs => if ks.contains r then xs.filterMap Src.reg? ++ ks else ks
    | _ => ks) ([] : List Nat)
  return Lean.toExpr (constants (d.body.filter fun (_,i) => (Instr.dsts i).any need.contains))

private theorem fixed : mapsAt mapRegs ([128, 512, 896, 1152].map place) text.program = true := by
  decide +kernel

theorem realizable_of {k : KLaunch} {d : KDecoded} (hc : Contract k) (ha : k.Admits d)
    (hd : decodeKernelText text = .ok d) (safe : (k.prog d).Safe) : Realizable (k.prog d) := by
  obtain rfl := Except.ok.inj (text.decoded.symm.trans hd)
  let g : Launched := { d := text.program, ℓ := k }
  have counts : Exist.Counts (k.prog text.program) :=
    Launches.own_plain (g := g) rfl ▸ counts_of_checks (g := g) barriers
  refine Exist.realizable_of_safe (Exist.fit_of_tiled text.decoded ha.tiles ha.even counts
    (syncs_of_checks (g := g) barriers) ?_ (of_mapsAt fixed ?_)) safe
  · intro p hp a head
    rw [hc.maps] at hp
    simp only [descriptors, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> cases head <;> exact (by decide : 2 ≤ 16)
  · intro n hn
    rw [hc.maps]
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl <;> rfl

end Lachesis.SparseAttention

#print axioms Lachesis.SparseAttention.realizable_of
