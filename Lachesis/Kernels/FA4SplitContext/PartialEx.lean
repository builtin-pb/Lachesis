import Kernels.FA4SplitContext.PartialQuad

/-! # Each ex2 consumes the corresponding lane of the packed FMA -/

namespace Lachesis.FA4SplitContext.Partial.Read
open Front Flow
open FA4Causal (G Weighs)
open FA4Causal.V (fma2 halfOf cellOf Twice two)

noncomputable def dst2 (pc : Nat) := (forward.line pc).2.dsts[1]?.getD 0

/-- Number of instructions per FMA with its unpack, including an optional input pack. -/
def fmaPC (lo gap k : Nat) := lo + (gap*(k+1)-2)

noncomputable def fmas (lo gap pc s c : Nat) (X : Nat → Nat) :=
  (List.range 32).all fun k =>
    let p := fmaPC lo gap k
    atPC p (.alu fma2 (dst p) [.reg (X k),.reg s,.reg c]) &&
    atPC (p+1) (.part (dst (p+1)) (dst2 (p+1)) (dst p)) &&
    atPC (probPC pc (2*k)) (.ex (P pc (2*k)) (dst (p+1))) &&
    atPC (probPC pc (2*k+1)) (.ex (P pc (2*k+1)) (dst2 (p+1)))

variable {lo gap pc s c u v : Nat} {f X y : Nat → Nat}

theorem weights (facts : Facts f lo (pc+112-lo))
    (len : gap=2 ∨ gap=3) (size : pc=lo+32*gap)
    (sites : fmas lo gap pc s c X) (q : quads pc)
    (scale : Twice (f s) u) (shift : Twice (f c) v)
    (input : ∀ i < 64, bits (f (X (i/2))) (32*(i%2)) 32 = y i) :
    ∀ i < 64, Weighs u v (y i) (f (P pc i)) (halfOf (cellOf fun j => f (quad pc j)) i) := by
  intro i hi
  have little : Facts f pc 112 := by
    intro m bound
    exact facts m (by simp only [Nat.ble_eq,Nat.blt_eq,Bool.and_eq_true] at bound ⊢; omega)
  let k := i/2
  have hk : k < 32 := by unfold k; omega
  have h := List.all_eq_true.mp sites k (List.mem_range.mpr hk)
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨fma,bits'⟩,a⟩,b⟩ := h
  have lo' : lo ≤ fmaPC lo gap k := by unfold fmaPC; rcases len with rfl|rfl <;> omega
  have hi' : fmaPC lo gap k + 1 < pc := by unfold fmaPC; rcases len with rfl|rfl <;> omega
  let p := fmaPC lo gap k
  have prod : fma2.gives [f (X k),f s,f c] (f (dst p)) := facts.atPC p lo' (by omega) fma
  have unpack : f (dst (p+1)) = bits (f (dst p)) 0 32 ∧
      f (dst2 (p+1)) = bits (f (dst p)) 32 32 := facts.atPC (p+1) (by omega) (by omega) bits'
  have mod : i%2 < 2 := by omega
  have lane := two prod mod
  simp only [List.map_cons,List.map_nil,scale.at mod,shift.at mod,show k=i/2 from rfl,input i hi] at lane
  refine ⟨_,lane,?_,round little q hi⟩
  rcases (by omega : i%2=0 ∨ i%2=1) with even|odd
  · rw [even,Nat.mul_zero,←unpack.1,show i=2*k by unfold k; omega]
    exact little.atPC (probPC pc (2*k)) (by unfold probPC; omega) (by unfold probPC; omega) a
  rw [odd,Nat.mul_one,←unpack.2,show i=2*k+1 by unfold k; omega]
  exact little.atPC (probPC pc (2*k+1)) (by unfold probPC; omega) (by unfold probPC; omega) b

end Lachesis.FA4SplitContext.Partial.Read
