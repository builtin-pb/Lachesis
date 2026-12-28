import Kernels.FA4Backward.Main.ComputeValueScan

/-! # The marked runs of the issue log -/

namespace Lachesis.Backward.Main.Issuer
open Front Setup

set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

variable {S : Launches} {D : Setup S} {t : S.Thread}
  {d k : Nat}

private theorem run (x : List Bool) (m i : Nat) (b : Bool) :
    (x ++ List.replicate m b)[i]? = some true ↔
      x[i]? = some true ∨ (x.length ≤ i ∧ i < x.length+m ∧ b=true) := by
  by_cases lt : i < x.length
  · rw [List.getElem?_append_left lt]
    simp [not_le.mpr lt]
  rw [List.getElem?_append_right (by omega),List.getElem?_eq_none (by omega : x.length ≤ i),
    List.getElem?_replicate]
  split
  · simp [show i < x.length+m by omega,show x.length ≤ i by omega]
  simp [show ¬i < x.length+m by omega]

private theorem alternate (i : Nat) (b : Bool) :
    (List.replicate 16 [false,b]).flatten[i]? = some true ↔
      i < 32 ∧ i%2=1 ∧ b=true := by
  have atPair := flatten_getElem? (zs:=List.replicate 16 [false,b]) (n:=2) (r:=i/2)
    (fun z h => by
      have e : z = [false,b] := by simpa using h
      rw [e]; rfl) (by omega : i%2 < 2)
  rw [Nat.div_add_mod] at atPair
  rw [atPair,List.getElem?_replicate]
  rcases (show i%2=0 ∨ i%2=1 by omega) with e|e
  · rw [e]; split <;> simp
  rw [e]
  split
  · simp [show i < 32 by omega]
  simp [show ¬i < 32 by omega]

private theorem pair_run (x : List Bool) (i : Nat) (b : Bool) :
    (x ++ (List.replicate 16 [false,b]).flatten)[i]? = some true ↔
      x[i]? = some true ∨
        (x.length ≤ i ∧ i < x.length+32 ∧ (i-x.length)%2=1 ∧ b=true) := by
  by_cases lt : i < x.length
  · rw [List.getElem?_append_left lt]
    simp [not_le.mpr lt]
  rw [List.getElem?_append_right (by omega),List.getElem?_eq_none (by omega : x.length ≤ i),
    alternate]
  simp [show i-x.length < 32 ↔ i < x.length+32 by omega,show x.length ≤ i by omega]

private theorem base_run (i m : Nat) :
    (List.replicate m false)[i]? = some true ↔ False := by
  rw [List.getElem?_replicate]
  split <;> simp

private theorem pairs_length (b : Bool) :
    (List.replicate 16 [false,b]).flatten.length = 32 := rfl

theorem warm_run (he : lane t = leader D t)
    (hit : ((warm D t).map (mark t d))[k]? = some true) :
    (7 ≤ k ∧ k < 15 ∧ d=0) ∨ (26 ≤ k ∧ k < 34 ∧ d=256) ∨ (42 ≤ k ∧ k < 50 ∧ d=128) := by
  rw [scan_warm he] at hit
  simp only [run,base_run,List.length_append,List.length_replicate,decide_eq_true_eq,Bool.false_eq_true,and_false,or_false,false_or] at hit
  omega

theorem middle_run (he : lane t = leader D t) (s : Nat)
    (hit : ((turn D t s).map (mark t d))[k]? = some true) :
    (4 ≤ k ∧ k < 12 ∧ d=0) ∨ (23 ≤ k ∧ k < 31 ∧ d=384) ∨
    (36 ≤ k ∧ k < 44 ∧ d=256) ∨ (k < 81 ∧ (k-49)%2=1 ∧ d=64) ∨
    (88 ≤ k ∧ k < 96 ∧ d=128) := by
  rw [scan_turn he] at hit
  simp only [run,pair_run,base_run,List.length_append,List.length_replicate,pairs_length,
    decide_eq_true_eq,Bool.false_eq_true,and_false,or_false,false_or] at hit
  omega

theorem drain_run (he : lane t = leader D t) (s : Nat)
    (hit : ((a1446 D t s).map (mark t d))[k]? = some true) :
    (9 ≤ k ∧ k < 17 ∧ d=384) ∨ (k < 57 ∧ (k-25)%2=1 ∧ d=64) := by
  rw [scan_drain he] at hit
  simp only [run,pair_run,base_run,List.length_append,List.length_replicate,
    decide_eq_true_eq,Bool.false_eq_true,and_false,or_false,false_or] at hit
  omega

end Lachesis.Backward.Main.Issuer
#print axioms Lachesis.Backward.Main.Issuer.middle_run
