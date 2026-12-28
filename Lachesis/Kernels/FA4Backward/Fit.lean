import Kernels.FA4Backward.Text
import Kernels.FA4Backward.Exist

/-! # Static conditions for realizing all five launches -/

namespace Lachesis.Backward
open Front Exist.PlacedMaps

/-- Lines 76–82 give seven parameter addresses. Each tensor copy gets its
generic address in four registers at its cvta.param site. -/
def mapRegs : List (Nat × Nat) :=
  ((List.range 7).map fun i => (24+i,slotSize*(15+i))) ++
  [(212,17),(233,17),(256,15),(277,15),(326,19),(347,19),(368,20),(389,21),(410,21),
   (458,18),(505,16),(523,15),(533,15),(567,20),(577,21),(587,21),(633,16)].flatMap
    fun (r,s) => let n := slotSize*s
                 [(r,n),(r+1,1),(r+2,paramGeneric+n),(r+3,paramGeneric+n)]

set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

theorem checked : ∀ d ∈ programs, checks d := by
  intro d hd
  simp only [programs,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl <;> decide +kernel

theorem fixed : ∀ (j : Nat) d, programs[j]? = some d →
    ∃ C, mapsAt C (if j = 1 then mapPlaces else []) d := by
  intro j d h
  simp only [programs] at h
  match j with
  | 0 => cases h; exact ⟨[], by decide +kernel⟩
  | 1 => cases h; exact ⟨mapRegs, by decide +kernel⟩
  | 2 => cases h; exact ⟨[], by decide +kernel⟩
  | 3 => cases h; exact ⟨[], by decide +kernel⟩
  | _+4 => cases h

theorem realizes {S : Launches} (ha : S.Admits programs) (hc : Contract S programs)
    (safe : S.prog.Safe) : Realizable S.prog :=
  runs_of_safe hc ha decoded checked fixed safe

end Lachesis.Backward

#print axioms Lachesis.Backward.realizes
