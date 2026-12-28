import Kernels.FA4Backward.Main.LoadReadWindow
import Kernels.FA4Backward.Main.LoadReadLoader

/-! # Bracketing each statistics read by its ready and reuse synchronization -/

namespace Lachesis.Backward.Main.Load
open Front Setup Exec
open FA4Causal (sm sm_eq)

set_option maxHeartbeats 520000
set_option maxRecDepth 13000

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {m i j k n h c p : Nat} {z : Feed} {b : Bool}
  {x y q f : H.E} {a : Tile.Plane} {v : Val} {r : Record}


open Compute (stage3 a1723)
open Main.Traffic (Section Parts StatAction gap dots logs lastPart)

def slotFeed (b : Bool) : Feed := if b then .dot else .log

def statGate (z : Feed) := if z = .log then 1 else 4

theorem stat_sites {a : Act}
    (entry : (Compute.iteration D t i)[j]? = some a)
    (form : shape t a m r) (hr : (H.runs t)[n]? = some r) (here : AtIssue H t n x)
    (zone : TileByte p ∨ 214016 ≤ p) (live : H.X.In x (some 1,sm c p)) :
    ∃ b, StatAction t b a ∧
      (slotFeed b).pollAt false D t i < (statBook D t).baseAt i+j ∧
      (statBook D t).baseAt i+j+1 < stage3 D t i (statGate (slotFeed b)) := by
  have one : (ids S.Thread (Nat × Nat) (Nat × Nat) Place S.host).Lone (some 1,sm c p) :=
    Launches.lone (by simp [sm_eq])
  have fromPart {o : Option Bool} {f : List Act} (eq : a ∈ f)
      (listed : ∀ x ∈ f, Section t (Parts t o) x) : ∃ b, o = some b ∧ StatAction t b a := by
    rcases (listed a eq).fits form with low|sel
    · have h := Main.Traffic.visit live here hr low
      simp only [sm_eq,Main.Traffic.skip] at h
      clear * - zone h
      unfold TileByte at zone
      omega
    rcases sel with ok|ds
    · exact ok
    have h := Main.Traffic.visit live here hr (Main.Traffic.ds ds form)
    simp only [sm_eq,Main.Traffic.withinSm,Main.Traffic.AreaDS] at h
    clear * - zone h
    unfold TileByte at zone
    omega
  rw [Main.Traffic.partition] at entry
  by_cases first : j < (a1723 t i).length
  · rw [List.getElem?_append_left first] at entry
    obtain ⟨b,ne,_⟩ := fromPart (List.mem_of_getElem? entry) Main.Traffic.start_part
    cases ne
  rw [List.getElem?_append_right (by omega)] at entry
  by_cases second : j-(a1723 t i).length < (logs D t i).length
  · rw [List.getElem?_append_left second] at entry
    obtain ⟨b,e,h⟩ := fromPart (List.mem_of_getElem? entry) Main.Traffic.log_part
    obtain rfl := Option.some.inj e
    refine ⟨false,h,?_⟩
    change (statBook D t).baseAt i + 0 < _ ∧
      _ < (statBook D t).baseAt i + (Compute.toGate D t i).length
    unfold Compute.toGate Compute.beforeFlush
    simp only [logs,a1723,List.length_append,List.length_cons,List.length_nil,↓reduceIte] at first second ⊢
    omega
  rw [List.getElem?_append_right (by omega)] at entry
  by_cases middle : j-(a1723 t i).length-(logs D t i).length < (gap D t i).length
  · rw [List.getElem?_append_left middle] at entry
    obtain ⟨b,ne,_⟩ := fromPart (List.mem_of_getElem? entry) Main.Traffic.middle_part
    cases ne
  rw [List.getElem?_append_right (by omega)] at entry
  by_cases last : j-(a1723 t i).length-(logs D t i).length-(gap D t i).length < (dots t i).length
  · rw [List.getElem?_append_left last] at entry
    obtain ⟨b,e,h⟩ := fromPart (List.mem_of_getElem? entry) Main.Traffic.dot_part
    obtain rfl := Option.some.inj e
    refine ⟨true,h,?_⟩
    change (statBook D t).baseAt i + (Compute.probabilities D t i).length < _ ∧
      _ < (statBook D t).baseAt i + (Compute.untilGate D t i 4).length
    simp only [Compute.untilGate,Compute.returned,Compute.a2697,logs,dots,gap,Compute.probabilities,Compute.lowActs,
      Compute.a2375,List.length_append,List.length_cons,List.length_nil] at middle last ⊢
    omega
  rw [List.getElem?_append_right (by omega)] at entry
  obtain ⟨_,ne,_⟩ := fromPart (List.mem_of_getElem? entry) Main.Traffic.last_part
  cases ne

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.stat_sites
