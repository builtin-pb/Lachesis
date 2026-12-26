import Kernels.FA4Causal.Host
import Proofs.Exist.Theorem
import Proofs.Exist.Decoded
import Proofs.Kit.Realizable

/-! # Where the kernel is safe, some run of it comes to its end -/

namespace Lachesis.FA4Causal
open Front

variable {k : KLaunch} {d : KDecoded} {q : Call}

/-- The registers that hold a map's place, and those it is reckoned from: each is written by one line. -/
def mapRegs : List (Nat × Nat) :=
  [(9, 1572864), (10, 1835008), (11, 2097152), (12, 2359296)] ++
  [(192, 2359296), (358, 1835008), (367, 1835008), (383, 1572864), (392, 1572864), (414, 1572864), (423, 1572864), (445, 2097152), (454, 2097152),
    (484, 1835008), (493, 1835008), (520, 2097152), (529, 2097152)].flatMap fun (r, n) => [(r, n), (r + 1, 1), (r + 2, paramGeneric + n), (r + 3, paramGeneric + n)]

/-- The places of the four maps. -/
def mapPlaces : List Nat := (List.range 4).map fun i => paramGeneric + 2 ^ 18 * (i + 6)

theorem maps_fixed (h : Setup k d q) : Exist.PlacedMaps.mapsAt mapRegs mapPlaces d = true := by
  unfold Exist.PlacedMaps.mapsAt
  rw [h.dec.body, h.dec.sregs]
  decide +kernel

theorem maps_placed (h : Setup k d q) : Exist.PlacedMaps (k.prog d) :=
  Exist.PlacedMaps.of_mapsAt (maps_fixed h) fun n hn => by
    rw [h.host.maps]
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hn
    have hi := List.mem_range.1 hi
    interval_cases i <;> rfl

theorem bars_literal (h : Setup k d q) : (d.body.all fun p => match p.2 with | .bar _ x f => (x matches .imm _) && (f matches .sync | .arrive) | _ => true) = true := by
  rw [h.dec.body]
  decide +kernel

/-- **Where the kernel is safe, some run of it comes to its end.** -/
theorem realizable_of (h : Setup k d q) (hd : decodeKernelText text = .ok d) (safe : (k.prog d).Safe) : Realizable (k.prog d) := by
  refine Exist.realizable_of_safe (Exist.fit_of_decoded hd h.host.cluster h.dec.peers (Exist.counts_of_immediate (bars_literal h))
    (Exist.syncs_of_immediate (bars_literal h)) ?_ (maps_placed h)) safe
  intro p hp a ha
  rw [h.host.maps] at hp
  simp only [Call.placed, Call.maps, Call.view, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.zipIdx_cons, List.zipIdx_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> (cases ha; exact (by decide : 2 ≤ 16))

#print axioms realizable_of
end Lachesis.FA4Causal
