import Kernels.FA4SplitContext.TileParam
import Kernels.FA4SplitContext.PrepareFields

/-! # The 128-byte descriptor and the sixteen words of its initial copy -/

namespace Lachesis.FA4SplitContext.Tile
open Front Lachesis.Flow Prepare

variable {L : Type} {e : Env Reg L}
  {S : Launches} {p f a : Launched} {t : S.Thread} {c : FA4SplitContext.Call}

structure Slot (e : Env Reg L) (a : Nat) (P D : Nat → List L) (ls : List L) : Prop where
  param : ∀ j < 8, e.elems (.sp .param) 8 2 (2^18*12+16*j) = some [P (2*j), P (2*j+1)]
  store : ∀ j < 4, e.elems (.sp .global) 8 4 (a+32*j) =
    some [D (4*j), D (4*j+1), D (4*j+2), D (4*j+3)]
  whole : e.bytes (.sp .global) 128 128 a = some ls
  length : ls.length = 128
  room : a+128 ≤ 2^64

theorem maps_aligned {k addr : Nat} {ls : List L} {sp : Win}
    (data : e.bytes sp k k addr = some ls) :
    (e.locate sp k addr).isSome ∧
      (List.range k).mapM (fun i => e.locate sp 1 (addr+i)) = some ls := by
  unfold Env.bytes at data
  cases h : (e.locate sp k addr).isSome
  · simp [h,guard] at data
  · simpa [h,guard] using data

def paramWord (t : S.Thread) (j : Nat) := field t 11 (8*j) 8

theorem param_pair (H : History c S p f a) (ht : t.1.val = 1)
    (j : Nat) (hj : j < 8) :
    (S.prog.env t).elems (.sp .param) 8 2 (2^18*12+16*j) =
      some [paramWord t (2*j), paramWord t (2*j+1)] := by
  have word (i : Nat) (hi : i < 16) := at_field H ht (j:=11) (width:=8) (off:=8*i)
    (by decide) (by decide) (by decide +kernel) (by omega)
    (by change _ ≤ 128; omega) (by decide +kernel)
  have pair := at_field H ht (j:=11) (width:=16) (off:=16*j)
    (by decide) (by decide) (by decide +kernel) (by omega)
    (by change _ ≤ 128; omega) (by decide +kernel)
  obtain ⟨_,left⟩ := maps_aligned (word (2*j) (by omega))
  obtain ⟨_,right⟩ := maps_aligned (word (2*j+1) (by omega))
  rw [show 8*(2*j) = 16*j by omega] at left
  rw [show 8*(2*j+1) = 16*j+8 by omega,← Nat.add_assoc] at right
  have al : ((S.prog.env t).locate (.sp .param) (8*2) (2^18*12+16*j)).isSome :=
    (maps_aligned pair).1
  simp only [Env.elems,al,guard,↓reduceIte,Option.bind_eq_bind,Option.pure_def,Option.bind_some,
    show List.range 2 = [0,1] from rfl,List.mapM_cons,List.mapM_nil,Nat.zero_mul,Nat.one_mul,
    Nat.add_zero,left,right,paramWord]
  rw [show 8*(2*j) = 16*j by omega,show 8*(2*j+1) = 16*j+8 by omega]

#print axioms param_pair
end Lachesis.FA4SplitContext.Tile
