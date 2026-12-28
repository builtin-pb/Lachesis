import Kernels.FA4Backward.Main.LoadReadSelected
import Kernels.FA4Backward.Main.PulseChecks

/-! # Following the two acquiring waits in the issuing warp -/

namespace Lachesis.Backward.Main.Issuer.Selected
open Front Setup Chunks Main.Bundle Load Pulse

set_option maxHeartbeats 1400000
set_option maxRecDepth 16384

variable {S : Launches} {D : Setup S} {t : S.Thread} {i s : Nat}

theorem listen72 (h : Selected D t) (hs : s < work D t) (i : Nat) :
    (Main.actions D t)[at72 D t (s+1)+1]? = some after ∧
      at72 D t (s+1)+1 < site D t (dvAt s i) := by
  rw [at72,Nat.add_sub_cancel]
  cases s with
  | zero =>
    have eq : wait72 D t 1 = 36 := by
      simp [wait72,first72,initial88,Feed.usingTile,a887,a960,Chunks.score,eight,
        report,picked,gate,h.elect]
    rw [eq]
    constructor
    · rw [Nat.add_assoc]
      apply (mma_exact D h.role h.even).get (i:=0) (by change 0 < work D t-1+2; omega)
      change (warm D t ++ _)[36+1]? = _
      simp only [warm,a887,a960,Chunks.score,eight,report,picked,gate,h.elect,↓reduceIte]
      rfl
    rw [start_site]
    simp only [site,dvAt,↓reduceIte]
    omega
  | succ s =>
    have mid : s < work D t-1 := by omega
    constructor
    · rw [Nat.add_assoc]
      apply (mma_exact D h.role h.even).get (i:=s+1) (by change s+1 < work D t-1+2; omega)
      simp only [mmaBook,Book.sandwich,ite_eq_left mid,turn,wait72,joined]
      apply Feed.follow_get
      rfl
    have sum := (turn_sites h.elect s).1
    rw [turn,List.length_append] at sum
    have last : (a1398 D t s).length = 13 := by
      simp [a1398,a1404,Chunks.kv,eight,report,picked,gate,h.elect]
    rw [last] at sum
    rw [page_site h.elect (by omega)]
    simp only [site,dvAt,Nat.succ_ne_zero,Nat.add_sub_cancel,↓reduceIte,wait72,joined]
    omega

theorem listen88 (h : Selected D t) (hs : s < work D t) (i : Nat) :
    (Main.actions D t)[at88 D t (s+1)+1]? = some after ∧
      at88 D t (s+1)+1 < site D t (dkAt D t s i) := by
  rw [at88]
  by_cases mid : s < work D t-1
  · have eq : wait88 D t (s+1) = 17 := by
      simp [wait88,Feed.usingTile,mid,a1117,Chunks.score,eight,report,picked,gate,h.elect]
    rw [eq]
    constructor
    · rw [Nat.add_assoc]
      apply (mma_exact D h.role h.even).get (i:=s+1) (by change s+1 < work D t-1+2; omega)
      simp only [mmaBook,Book.sandwich,ite_eq_left mid,turn,a1114,a1117,
        Chunks.score,eight,report,picked,gate,h.elect,↓reduceIte]
      rfl
    rw [page_site h.elect hs]
    have lt : 18 < (if s = more D t then 9 else 23) := by
      rw [if_neg (show s ≠ more D t from mid.ne)]; decide
    unfold site dkAt
    omega
  have last : s = work D t-1 := by omega
  have eq : wait88 D t (s+1) = 3 := by
    simp [wait88,Feed.usingTile,mid,report,picked,gate,h.elect]
  rw [eq]
  constructor
  · rw [Nat.add_assoc]
    apply (mma_exact D h.role h.even).get (i:=s+1) (by change s+1 < work D t-1+2; omega)
    simp only [mmaBook,Book.sandwich,ite_eq_right mid,a1446,report,picked,gate,h.elect,↓reduceIte]
    rfl
  rw [page_site h.elect hs]
  have lt : 4 < (if s = more D t then 9 else 23) := by
    rw [if_pos (show s = more D t from last)]; decide
  unfold site dkAt
  omega

end Lachesis.Backward.Main.Issuer.Selected
#print axioms Lachesis.Backward.Main.Issuer.Selected.listen72
#print axioms Lachesis.Backward.Main.Issuer.Selected.listen88
