import Kernels.SpeculativeTree.FinePhaseCount
import Kernels.SpeculativeTree.ChunkSlot
import Kernels.SpeculativeTree.Possible

/-! # Eliminate same-phase interference by object and byte -/

namespace Lachesis.SpeculativeTree.Fine
open Front FinalShared
open CoarseStage (crossing)
variable {S : Launches} {x : Batch} {t : S.Thread} {fp : List Location}
  {y p v n u o : Nat} {name : String}

theorem Fetch.positive (h : Fetch x t y p fp v) : 0 < p := by cases h <;> decide

open private inject from Kernels.SpeculativeTree.ChunkSlot in
theorem Fetch.overlap (ht : t.2.2.val < 1024) (h : Fetch x t y p fp v)
    (atByte : (some t.1.val,.byte name (some (t.2.1.val,none)) o) ∈ fp)
    (possible : History.Possible (barrierSite x t.2.1.val (p-1)) u name o) :
    u = t.2.2.val ∧ p = 5 ∧ ∃ c, crossing x t.2.1.val = some c := by
  cases h <;> obtain ⟨j,hj,he⟩ := AllReduce.sharedBytes.mem.mp atByte <;>
    simp only [Prod.mk.injEq,Loc.byte.injEq] at he <;>
    obtain ⟨_,rfl,_,rfl⟩ := he
  case copy hs hc _ _ =>
    simp [History.Possible,barrierSite] at possible
    rcases possible with ⟨eq,_⟩|⟨s,lt,eq,_⟩
    · exact ((inject hs (show 0 < 3 by decide)).2.2.2.1 eq).elim
    exact ((inject hs lt).1 eq).elim
  case selected => simp [History.Possible,barrierSite,show scalarName 2 ≠ dynName by decide] at possible
  case scaled => simp [History.Possible,barrierSite,show scalarName 0 ≠ dynName by decide] at possible
  case aggregate => simp [History.Possible,barrierSite,show scalarName 1 ≠ dynName by decide] at possible
  case previous => simp [History.Possible,barrierSite] at possible; omega
  case warp hc _ _ _ =>
    simp [History.Possible,barrierSite,hc] at possible
    exact ⟨by omega,rfl,_,hc⟩
  all_goals simp_all only [History.Possible,barrierSite,Option.some_ne_none,↓reduceIte]
  all_goals simp at possible <;> omega

end Lachesis.SpeculativeTree.Fine
