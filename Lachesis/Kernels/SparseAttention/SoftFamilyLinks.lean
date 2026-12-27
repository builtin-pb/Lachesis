import Kernels.SparseAttention.SoftFamilyVotes
import Kernels.SparseAttention.SoftPeerOrder
import Kernels.SparseAttention.SoftLinkRow

/-! # Joining the product readbacks to all four softmax warps -/

namespace Lachesis.SparseAttention.Soft.Family
open Front
variable {k : KLaunch} {d : KDecoded} {runs : Thread k → List Rec}
  {c : Fin k.nctas} {r I g : Nat} {E : Type} {X : Exec (ids (Thread k) Nat Nat Loc) E}
  {acc seed : Nat → Nat → Nat → Nat} {out : Nat → Nat → Nat}

def Ordered (F : Family k runs c r I) (X : Exec (ids (Thread k) Nat Nat Loc) E) : Prop :=
  ∀ b < 2, ∀ h < 64, PeerOrder X (F.thread (1-b) h) (F.thread b h)
    (F.lane (1-b) h) (F.lane b h) r

def Masks (F : Family k runs c r I) : Prop :=
  ∀ b < 2, ∀ h < 64, ∀ j < tiles k r, ((F.lane b h).stage j).tile.mask =
    maskWord k r (64*j+32*b)

theorem links (F : Family k runs c r I) (hg : g < 2)
    (met : (k.prog d).Met runs) (exe : (k.prog d).Executes runs X) (ha : X.Admitted)
    (order : F.Ordered X) (mask : F.Masks)
    (prod : Products k d r g (F.part g) (F.last g) acc seed out) :
    Links k d r g (F.part g) (F.last g) acc seed out := by
  have reverse (b : Nat) (hb : b < 2) (h : Nat) (hh : h < 64) :
      PeerOrder X (F.thread b h) (F.thread (1-b) h) (F.lane b h) (F.lane (1-b) h) r := by
    have o := order (1-b) (by omega) h hh
    rwa [show 1-(1-b) = b by omega] at o
  refine ⟨prod,fun j hj b hb h hh =>
      ⟨mask b hb (32*g+h) (by omega) j hj,F.tile hg hj hb hh⟩,?_,?_,
    fun _ hj _ hb _ hh => F.move met hg hj hb hh,fun _ hb _ hh => F.finish hg hb hh,?_,
    fun _ hb _ hh => F.live met hg hb hh⟩
  · intro j hj b hb h hh
    have hi : 32*g+h < 64 := by omega
    exact (order b hb _ hi).read (reverse b hb _ hi)
      (F.valid _ (by omega) _ hi) (F.valid _ hb _ hi) exe ha (F.partners hb hi) hj
  · intro j hj b hb h hh
    have hi : 32*g+h < 64 := by omega
    exact (order b hb _ hi).maximum (reverse b hb _ hi)
      (F.valid _ (by omega) _ hi) (F.valid _ hb _ hi) exe ha (F.partners hb hi) hj
  · intro b hb h hh
    have hi : 32*g+h < 64 := by omega
    exact (order b hb _ hi).total (reverse b hb _ hi)
      (F.valid _ (by omega) _ hi) (F.valid _ hb _ hi) exe ha (F.partners hb hi)

end Lachesis.SparseAttention.Soft.Family
#print axioms Lachesis.SparseAttention.Soft.Family.links
