import Kernels.AllReduce.Claim
import Kernels.AllReduce.Complete

namespace Lachesis.AllReduce
open Front

theorem results : ∀ ds, texts.mapM (decodeKernelText · (dependent := true)) = .ok ds → ∀ C S, Contract C S ds → S.Admits ds →
    ∀ runs, S.prog.Runs runs → S.prog.Complete runs → ∀ (E : Type) (X : Exec _ E), S.prog.Executes runs X → X.Admitted → Output S C X := by
  intro ds hd
  rw [texts_read] at hd
  cases hd
  intro C S host admits runs run done E X full ok
  exact (History.of host admits run.issued full ok).result full done

end Lachesis.AllReduce
#print axioms Lachesis.AllReduce.results
