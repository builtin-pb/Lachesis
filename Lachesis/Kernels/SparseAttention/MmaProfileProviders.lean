import Kernels.SparseAttention.MmaProfileGather
import Kernels.SparseAttention.MmaProfileRotary

/-! # The elected gather lanes and the two rotary warps of a visit -/

namespace Lachesis.SparseAttention
open Front

variable {k : KLaunch} {d : KDecoded} {runs : Thread k → List Rec} {c : Fin k.nctas}
  {r p I : Nat} {jobs : List Nat}

structure Mma.Providers (k : KLaunch) (runs : Thread k → List Rec) (c : Fin k.nctas)
    (r p I : Nat) where
  group : Nat → Thread k
  lane : Nat → Thread k
  gather : ∀ u, Gather.Profile (group u) (runs (group u)) r p I
  rotary : ∀ l, Rotary.Profile (lane l) (runs (lane l)) r p I
  blockG : ∀ u, (group u).1 = c
  blockR : ∀ l, (lane l).1 = c
  idG : ∀ u < 4, wp (group u)-4 = u
  idR : ∀ l < 64, (lane l).2.val-320 = l
  leader : ∀ u, elected (group u)

structure Mma.Providers.Stamped (A : Mma.Providers k runs c r p I)
    (mark : Thread k → Nat → MbOp → Prop) : Prop where
  gather : ∀ u, Tree.Stamped (mark (A.group u)) (A.gather u).items (A.gather u).pos
  rotary : ∀ l, Tree.Stamped (mark (A.lane l)) (A.rotary l).items (A.rotary l).pos

theorem Visit.providers {mark : Thread k → Nat → MbOp → Prop} (v : Visit k c 0 0 jobs r p I) (H : Setup k d)
    (paths : ∀ t : Thread k, t.1 = c → Tree.Traced (runs t) (mark t) 0 (Tree.program t jobs)) :
    ∃ A : Mma.Providers k runs c r p I, A.Stamped mark := by
  let group := fun u : Nat => ((c,⟨32*(4+u%4)+k.leader c (4+u%4) full%32,
    by rw [H.nthreads]; omega⟩) : Thread k)
  let lane := fun l : Nat => ((c,⟨320+l%64,by rw [H.nthreads]; omega⟩) : Thread k)
  have warp (u : Nat) : wp (group u) = 4+u%4 := by unfold wp group; dsimp only; omega
  have leader (u : Nat) : elected (group u) := by
    unfold elected
    rw [warp]
    unfold ln group
    dsimp only
    omega
  have atG (u : Nat) : ∃ w : Gather.Profile (group u) (runs (group u)) r p I,
      Tree.Stamped (mark (group u)) w.items w.pos :=
    Visit.gather (t := group u) v (paths _ rfl) (by rw [warp]; omega) (leader u)
  have atR (l : Nat) : ∃ w : Rotary.Profile (lane l) (runs (lane l)) r p I,
      Tree.Stamped (mark (lane l)) w.items w.pos :=
    Visit.rotary (t := lane l) v (paths _ rfl) (by unfold wp lane; dsimp only; omega)
  choose gather stampG using atG
  choose rotary stampR using atR
  exact ⟨⟨group,lane,gather,rotary,
    fun _ => rfl,fun _ => rfl,fun u hu => by rw [warp]; omega,
    fun l hl => by unfold lane; dsimp only; omega,leader⟩,stampG,stampR⟩

end Lachesis.SparseAttention
#print axioms Lachesis.SparseAttention.Visit.providers
