import Kernels.SparseAttention.SoftRows
import Kernels.SparseAttention.SoftPeer

/-! # Index the four warps by side and physical head

One side owns the first and the other the second 32 score columns.
On each side there is a lane for each of the 64 physical query heads. -/

namespace Lachesis.SparseAttention
open Front

variable {k : KLaunch} {d : KDecoded} {runs : Thread k → List Rec}
  {c : Fin k.nctas} {r p I b h g : Nat}

namespace Soft

structure Family (k : KLaunch) (runs : Thread k → List Rec) (c : Fin k.nctas) (r I : Nat) where
  thread : Nat → Nat → Thread k
  clock : Nat → Nat
  lane : Nat → Nat → Profile
  block : ∀ b < 2, ∀ h < 64, (thread b h).1 = c
  index : ∀ b < 2, ∀ h < 64, (thread b h).2.val = 64*b+h
  valid : ∀ b < 2, ∀ h < 64,
    (lane b h).Valid (thread b h) (runs (thread b h)) r I (clock (2*b+h/32))

namespace Family
variable (F : Family k runs c r I)

def part (g j b h : Nat) := ((F.lane b (32*g+h)).stage j).tile
def last (g b h : Nat) := (F.lane b (32*g+h)).last
def vectors (b j h : Nat) := (F.lane b h).vs j

def Timed (H : History k d) (f : Family k H.runs c r I) (p : Nat) : Prop :=
  ∀ b < 2, ∀ h < 64, Named.Clock H (f.thread b h) (f.clock (2*b+h/32)) (2*I) (I+5*p)

def Stamped (mark : Thread k → Nat → MbOp → Prop) : Prop :=
  ∀ b < 2, ∀ h < 64, (F.lane b h).Stamped k r (mark (F.thread b h))

theorem warp (hb : b < 2) (hh : h < 64) : wp (F.thread b h) = 2*b+h/32 := by
  unfold wp
  rw [F.index _ hb _ hh]
  omega

theorem partners (hb : b < 2) (hh : h < 64) :
    Partners (F.thread (1-b) h) (F.thread b h) := by
  have hn : 1-b < 2 := by omega
  refine Partners.of_head (g := h/32) (h := h%32)
    ((F.block _ hn _ hh).trans (F.block _ hb _ hh).symm) hb (by omega) (by omega) ?_ ?_
  · rw [F.index _ hn _ hh]; omega
  · rw [F.index _ hb _ hh]; omega

end Family
end Soft

theorem Visit.family {mark : Thread k → Nat → MbOp → Prop} {jobs : List Nat} (v : Visit k c 0 0 jobs r p I) (H : History k d)
    (met : (k.prog d).Met H.runs)
    (paths : ∀ t : Thread k, t.1 = c → Tree.Traced (H.runs t) (mark t) 0 (Tree.program t jobs)) :
    ∃ F : Soft.Family k H.runs c r I, F.Timed H p ∧ F.Stamped mark := by
  choose! clock obs using v.profiles H met paths
  let who := fun b h : Nat => ((c,⟨(64*b+h)%128,by rw [H.setup.nthreads]; omega⟩) : Thread k)
  have index : ∀ b < 2, ∀ h < 64, (who b h).2.val = 64*b+h :=
    fun b hb h hh => Nat.mod_eq_of_lt (by omega)
  have available : ∀ b < 2, ∀ h < 64, ∃ x : Soft.Profile,
      x.Valid (who b h) (H.runs (who b h)) r I (clock (2*b+h/32)) ∧
        Named.Clock H (who b h) (clock (2*b+h/32)) (2*I) (I+5*p) ∧ x.Stamped k r (mark (who b h)) := by
    intro b hb h hh
    exact obs _ (by omega : 2*b+h/32 < 4) _ rfl (by unfold wp; rw [index _ hb _ hh]; omega)
  obtain ⟨x,_⟩ := available 0 (by decide) 0 (by decide)
  let _ : Nonempty Soft.Profile := ⟨x⟩
  choose! lane valid using available
  exact ⟨⟨who,clock,lane,fun _ _ _ _ => rfl,index,fun b hb h hh => (valid b hb h hh).1⟩,
    fun b hb h hh => (valid b hb h hh).2.1,fun b hb h hh => (valid b hb h hh).2.2⟩

end Lachesis.SparseAttention
#print axioms Lachesis.SparseAttention.Visit.family
