import Kernels.FA4Backward.Main.LoadReadLease

/-! # Instantiating the operand lifetimes at the product sites -/

namespace Lachesis.Backward.Main.Load
open Front Setup Exec

set_option maxHeartbeats 460000
set_option maxRecDepth 12288

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {m i j : Nat} {p : Nat → Nat}

open Issuer
set_option linter.unusedSimpArgs false

theorem Lease.k (who : Selected D t) (hm : m < work D t) (hi : i < 8) :
    Lease D t .k m (scoreAt m i) := by
  refine ⟨(who.score_operand hm hi).2,?_,?_⟩
  · intro n lt; exact (lt_irrefl 0 lt).elim
  intro _
  exact scores_before_end who hm hi

theorem Lease.v (who : Selected D t) (hm : m < work D t) (hi : i < 8) :
    Lease D t .v m (gvAt m i) := by
  refine ⟨(who.gv_operand hm hi).2,?_,?_⟩
  · intro n lt; exact (lt_irrefl 0 lt).elim
  intro _
  exact gv_before_end who hm hi

theorem Lease.q (who : Selected D t) (hm : m < work D t) (hi : i < 8) :
    Lease D t .q m (scoreAt m i) := by
  have ok := (who.score_operand hm hi).1
  exact ⟨ok.1,fun _ _ => ok.2,by simp⟩

theorem Lease.gt (who : Selected D t) (hm : m < work D t) (hi : i < 8) :
    Lease D t .gt m (gvAt m i) := by
  have ok := (who.gv_operand hm hi).1
  exact ⟨ok.1,fun _ _ => ok.2,by simp⟩

theorem Lease.g (who : Selected D t) (hm : m < work D t) (hi : i < 8) :
    Lease D t .g m (dvAt m i) := by
  have ok := (who.dv_operand hm hi).1
  exact ⟨ok.1,fun _ _ => ok.2,by simp⟩

theorem Lease.qt (who : Selected D t) (hm : m < work D t) (hi : i < 8) :
    Lease D t .qt m (dkAt D t m i) := by
  have ok := (who.dk_operand hm hi)
  exact ⟨ok.1,fun _ _ => ok.2,by simp⟩

theorem Lease.kt (who : Selected D t) (hm : m < work D t) (hi : i < 8) (hj : j < 2) :
    Lease D t .kt m (dqAt D t m j i) :=
  ⟨who.dq_operand hm hi hj,fun _ lt => (lt_irrefl 0 lt).elim,by simp⟩

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.Lease.qt
