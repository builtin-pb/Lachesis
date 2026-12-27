import Kernels.SparseAttention.SoftRead
import Kernels.SparseAttention.OutputWords

/-! # Each exponential is used twice

The packed f32 sums run down the even and odd columns separately.
The same exponential words are converted to BF16 for the PV product. -/

namespace Lachesis.SparseAttention.Soft
open Front
open Lachesis.Float (f32)

def rounded (q : Nat → Nat) (i : Nat) := bits (q (i/2)) (16*(i%2)) 16

def Powered (score : Nat → Nat) (scale center old factor total : Nat) (q : Nat → Nat) : Prop :=
  ∃ (p : Nat → Nat) (z : Nat), G .neg [center] z ∧
    (∀ i < 32, ∃ a, G .fma [component score i,scale,z] a ∧
      Float.Holds .ex2 false [a] (p i) ∧ Half (p i) (rounded q i)) ∧
    Total p old factor total ∧ ∀ j < 16, q j < 2^32

def PowerStep (score scale z prev sum p q : Nat) : Prop :=
  (∀ i < 2, ∃ a, G .fma [bits score (32*i) 32,scale,z] a ∧
    Float.Holds .ex2 false [a] (bits p (32*i) 32) ∧
    Half (bits p (32*i) 32) (bits q (16*i) 16)) ∧
  (∀ i < 2, G .add [bits prev (32*i) 32,bits p (32*i) 32] (bits sum (32*i) 32)) ∧
  q < 2^32

theorem scale_lt (k : KLaunch) : scale2 k < 2^32 := by
  unfold scale2 field Nat.field
  exact Nat.mod_lt _ (by decide)

set_option maxHeartbeats 900000 in
theorem powerStep {score scale z a lo hi : Nat}
    (hs : scale < 2^32) (hz : z < 2^32)
    (ha : (AluOp.flt .fma f32 2 .rn false false).gives
      [score,cat 32 scale scale,cat 32 z z] a)
    (hx : Float.Holds .ex2 false [bits a 0 32] lo)
    (hy : Float.Holds .ex2 false [bits a 32 32] hi) ⦃prev sum q : Nat⦄
    (hu : (AluOp.flt .add f32 2 .rn false false).gives [prev,cat 32 hi lo] sum)
    (hq : Output.roundPair.gives [hi,lo] q) :
    PowerStep score scale z prev sum (cat 32 hi lo) q := by
  obtain ⟨h0,h1,h2⟩ := FA4Causal.V.halves hq
  refine ⟨?_,fun i h => Float.packed_lane hu h,h2⟩
  intro i h
  have f := Float.packed_lane ha h
  simp only [List.map_cons,List.map_nil,bits_cat h hs hs,bits_cat h hz hz,ite_self] at f
  refine ⟨_,f,?_⟩
  rw [bits_cat h hx.1 hy.1]
  rcases (show i = 0 ∨ i = 1 from (by decide : ∀ i < 2, i = 0 ∨ i = 1) i h) with rfl | rfl
  · exact ⟨hx,h0⟩
  · exact ⟨hy,h1⟩

theorem powered {score p q s : Nat → Nat} {scale center old factor z add total : Nat}
    (hz : G .neg [center] z) (zero : s 0 = 0)
    (steps : ∀ i < 16, PowerStep (score i) scale z (s i) (s (i+1)) (p i) (q i))
    (ha : G .add [bits (s 16) 0 32,bits (s 16) 32 32] add)
    (hf : G .fma [old,factor,add] total) :
    Powered score scale center old factor total q := by
  refine ⟨component p,z,hz,fun i hi => (steps (i/2) (by omega)).1 (i%2) (by omega),
    ⟨_,_,_,?_,?_,ha,hf⟩,fun j hj => (steps j hj).2.2⟩
  · refine ⟨fun i => bits (s i) 0 32,by simp [zero,bits],rfl,?_⟩
    intro i hi
    simp only [component,show 2*i/2 = i by omega,show 2*i%2 = 0 by omega]
    exact (steps i hi).2.1 0 (by decide)
  · refine ⟨fun i => bits (s i) 32 32,by simp [zero,bits],rfl,?_⟩
    intro i hi
    simp only [component,show (2*i+1)/2 = i by omega,show (2*i+1)%2 = 1 by omega]
    exact (steps i hi).2.1 1 (by decide)

end Lachesis.SparseAttention.Soft
