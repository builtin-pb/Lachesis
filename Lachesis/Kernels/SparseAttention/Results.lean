import Kernels.SparseAttention.Spec

namespace Lachesis.SparseAttention
open Front

def Results (text : String) : Prop :=
  ∀ d, decodeKernelText text = .ok d → ∀ k, Contract k → k.Admits d →
    ∀ runs, (k.prog d).Runs runs → (k.prog d).Complete runs → ∀ (E : Type) (X : Exec _ E),
      (k.prog d).Executes runs X → X.Admitted → Output k d X

end Lachesis.SparseAttention
