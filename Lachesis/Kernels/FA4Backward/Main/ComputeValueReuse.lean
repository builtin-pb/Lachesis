import Kernels.FA4Backward.Main.ComputeValueChosen
import Kernels.FA4Backward.Main.PulseChecks

/-! # Fences at the three reuse sites of the high S columns

The final dQ has no intervening S, so the direct wait for the last
dQ reader lies immediately before the tail fence. -/

namespace Lachesis.Backward.Main.Issuer.Selected
open Front Setup Pulse Load Chunks Main.Bundle

set_option maxHeartbeats 1400000
set_option maxRecDepth 16000

variable {S : Launches} {D : Setup S} {t : S.Thread} {i j : Nat}

theorem before_query (ht : Selected D t) (hi : i < work D t) :
    ∃ k, (Main.actions D t)[k]? = some after ∧
    at96 D t (i+1) < k ∧ k < site D t (dqAt D t i 0 0) ∧
    (i = work D t-1 → at152 D t i < k) := by
  by_cases mid : i < work D t-1
  · refine ⟨(mmaBook D t).baseAt (i+1)+48,?_,?_,?_,fun bad => (mid.ne bad).elim⟩
    · apply (mma_exact D ht.role ht.even).get (i:=i+1) (by change i+1 < work D t-1+2; omega)
      simp only [mmaBook,Book.sandwich,ite_eq_left mid,turn,a1114,a1117,aK,a1208,a1210,
        Chunks.score,Chunks.kv,eight,report,picked,gate,ht.elect,↓reduceIte]
      rfl
    · simp [at96,wait96,mid,steady96,a1114,a1117,aK,a1210,Chunks.score,Chunks.kv,eight,
        report,picked,gate,ht.elect]
    rw [page_site ht.elect hi]
    unfold site dqAt more
    rw [ite_eq_right mid.ne]
    omega
  have last : i = work D t-1 := by omega
  refine ⟨(mmaBook D t).baseAt (i+1)+24,?_,?_,?_,?_⟩
  · apply (mma_exact D ht.role ht.even).get (i:=i+1) (by change i+1 < work D t-1+2; omega)
    simp only [mmaBook,Book.sandwich,ite_eq_right mid,a1446,aK,Chunks.kv,eight,report,
      picked,gate,ht.elect,↓reduceIte]
    rfl
  · simp [at96,wait96,mid,tail96,aK,Chunks.kv,eight,report,picked,gate,ht.elect]
  · rw [page_site ht.elect hi]
    unfold site dqAt more
    rw [ite_eq_left last]
    omega
  intro _
  simp [at152,wait152,mid,tail96,aK,Chunks.kv,eight,report,picked,gate,ht.elect]

theorem before_score (ht : Selected D t) (hi : i+1 < work D t) :
    ∃ k, (Main.actions D t)[k]? = some after ∧
    at152 D t i < k ∧ k < site D t (scoreAt (i+1) 0) := by
  have mid : i < work D t-1 := by omega
  refine ⟨(mmaBook D t).baseAt (i+1)+2,?_,?_,?_⟩
  · apply (mma_exact D ht.role ht.even).get (i:=i+1) (by change i+1 < work D t-1+2; omega)
    simp only [mmaBook,Book.sandwich,ite_eq_left mid,turn,a1114]
    rfl
  · simp [at152,wait152,mid]
  rw [page_site ht.elect (by omega)]
  simp only [scoreAt,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel]
  unfold site
  omega

theorem before_reuse (ht : Selected D t) (hi : i+1 < work D t)
    (late : (i+2 < work D t ∧ scoreAt (i+2) 0 ≤ j) ∨
      (i+2 = work D t ∧ dqAt D t (i+1) 0 0 ≤ j)) :
    ∃ k, (Main.actions D t)[k]? = some after ∧
    at152 D t (i+1) < k ∧ k < site D t j := by
  rcases late with ⟨mid,lo⟩|⟨last,lo⟩
  · obtain ⟨k,step,lt,up⟩ := ht.before_score mid
    exact ⟨k,step,lt,up.trans_le (by unfold site; exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left lo _) _) _)⟩
  obtain ⟨k,step,_,up,lt⟩ := ht.before_query hi
  exact ⟨k,step,lt (by omega),up.trans_le (by unfold site; omega)⟩

end Lachesis.Backward.Main.Issuer.Selected
#print axioms Lachesis.Backward.Main.Issuer.Selected.before_reuse
