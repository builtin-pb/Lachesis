import Kernels.SparseAttention.MmaProfileInputs
import Kernels.SparseAttention.OutputCaller
import Kernels.SparseAttention.SoftFamilyLinks
import Kernels.SparseAttention.Close

/-! # The observed result of either half of a visited row

The witnesses are common across all features. The row and its final
stores exist even for an unwritten half. The host's written-argument
condition is used only to interpret the packed numerical reads. -/

namespace Lachesis.SparseAttention.Mma
open Front

variable {k : KLaunch} {d : KDecoded} {E : Type} {X : Exec (ids (Thread k) Nat Nat Loc) E}
    {runs : Thread k → List Rec} {t : Thread k} {r p I g : Nat}
    {w : Profile t (runs t) r p I} {M : Events X w}
    {A : Providers k runs t.1 r p I} {F : Soft.Family k runs t.1 r I}

theorem Paired.row (paired : Paired M F) (order : Ordered M A)
    (peer : F.Ordered X) (mask : F.Masks) (pub : Output.Publication F X) (ro : ReadOnly X)
    (H : Setup k d) (met : (k.prog d).Met runs)
    (exe : (k.prog d).Executes runs X) (ha : X.Admitted) (hr : r < rows k) (hg : g < 2) :
    ∃ y, Stores k r X g y ∧ (Written k r g →
      Computes k d r g false y ∧ (Ordinary k d r g →
        Computes k d r g true y ∧ ∀ h < 32, ∀ e < 512,
          Close k d r (32*g+h) e (y.out h e) (y.lse h))) := by
  obtain ⟨S⟩ := scaled F
  refine ⟨_,pub.stores H exe ha hr hg (fun j h => M.acc j (32*g+h)),?_⟩
  intro written
  have prod := paired.products exe ha hg (order.inputs H exe ha ro hr written) S
  have c := (F.links hg met exe ha peer mask prod).computes
  exact ⟨c,fun ordinary =>
    ⟨ordinary.logical c (by have := H.pool_lt; omega),fun _ hh _ he => ordinary.close H hr c hh he⟩⟩

end Lachesis.SparseAttention.Mma
#print axioms Lachesis.SparseAttention.Mma.Paired.row
