import Kernels.FA4Backward.SafeValid
import Kernels.FA4Backward.Post.SafeHang
import Kernels.FA4Backward.Integrate

/-! # Whole-program consequences of the paired kernel obligations -/

namespace Lachesis.Backward
open Front Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {S : Launches} {H : History S}

theorem Main.Guarded.sound (local_ : Main.Guarded H) (D : Setup S)
    (ex : S.prog.Executes H.runs H.X) (clean : ¬ H.X.Failed) (retry : ¬ H.X.RetryCancel) :
    ¬ H.X.Wrong ∧ (S.prog.Complete H.runs → ¬ H.X.Faulty) := by
  have wrong : ¬H.X.Wrong := by
    rintro (race|⟨e,obj,w,l,rf,old,_⟩|phase|bad|cancel|fail)
    · exact local_.race D (.inl ex) race
    · obtain ⟨_,num⟩ := (local_.fed D (.inl ex)).source H.ok obj rf
      cases old.symm.trans num
    · exact local_.no_window D (.inl ex) phase
    · exact local_.valid D (.inl ex) bad
    · exact retry cancel
    exact clean fail
  refine ⟨wrong,?_⟩
  rintro done (error|life|leak)
  · exact wrong error
  · exact local_.lifetime D ex done life
  exact local_.free D ex done leak

theorem Setup.safe (D : Setup S)
    (local_ : ∀ H : History S, S.prog.Executes H.runs H.X → Main.Guarded H)
    (progress : ∀ σ : Stall S, σ.Earlier 1 → ∀ t : S.Thread, t.1.val = 1 →
      σ.Done t ∧ σ.Finished t) : S.prog.Safe := by
  obtain ⟨n,bound⟩ := History.bounded D
  refine ⟨⟨n,?_⟩,Stall.no_hangs D progress⟩
  intro runs hi E X ex hx
  let H := History.of hi ex hx
  obtain ⟨short,clean,retry⟩ := bound H ex
  exact ⟨short,(local_ H ex).sound D ex clean retry⟩

theorem account
    (local_ : ∀ {S : Launches} (_ : Setup S) (H : History S),
      S.prog.Executes H.runs H.X → Main.Guarded H)
    (compute : ∀ {S : Launches} (D : Setup S) (H : History S),
      S.prog.Executes H.runs H.X → S.prog.Complete H.runs →
      Confined D.c D.A.ℓ H.X → Main.Computation D H) : Accounted texts := by
  refine Accounted.of_main ?_ compute
  intro S D H ex w l e rf obj _ _
  obtain ⟨_,num⟩ := ((local_ D H ex).fed D (.inl ex)).source H.ok obj rf
  simp [num]

end Lachesis.Backward
#print axioms Lachesis.Backward.Setup.safe
#print axioms Lachesis.Backward.account
