import Kernels.FA4SplitContext.CopyPayment
import Kernels.FA4SplitContext.MatrixRingReader
import Kernels.FA4SplitContext.SoftRing

/-! # Two alternating barrier words per K or V slot

The slot (0 to 3) is fixed. Its m-th generation is the transfer s+4*m.
The same slot always carries either keys or values, so all generations
have identical transaction sizes. The loader tests both words for m
completed generations. The matrix warp tests the full word for m+1. -/
namespace Lachesis.FA4SplitContext.Tile.KV
open Front Flow Exec Ring2
open Corr.Fix (Block)
open Loader (Runner)
open Matrix (Reader)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t u : S.Thread} {B : Block c}
  {R : Runner H B t} {M : Reader H B u} {s i j k m n d p' : Nat}
  {e w q : H.E} {full : Bool}

def gen (s m : Nat) := s+4*m
def atWord (s : Nat) (full : Bool) := if full then fullOff s else emptyOff s

def mode (s : Nat) (full : Bool) : Mode :=
  if full then
    if s%2=0 then .ring [24576] [8192,8192,8192] else .ring [16384] [8192,8192]
  else .ring [0] []

inductive Wait (R : Runner H B t) (M : Reader H B u) (s : Nat) :
    Bool → Nat → H.E → Prop
  | test {idx b evt} (asked : R.Asked (gen s idx) b evt) : Wait R M s b idx evt
  | use {idx evt} (hk : gen s idx < 2*Soft.size B) (got : M.Took (gen s idx) evt) :
      Wait R M s true (idx+1) evt

inductive Arr (R : Runner H B t) (M : Reader H B u) (s : Nat) :
    Bool → Nat → Nat → H.E → Prop
  | fill {idx slot evt} (sent : R.Payment (gen s idx) slot evt) : Arr R M s true idx slot evt
  | give {idx evt} (hk : gen s idx < 2*Soft.size B) (done : M.Gave (gen s idx) evt) :
      Arr R M s false idx 0 evt

def plan (R : Runner H B t) (M : Reader H B u) (s : Nat) : Plan Bool H.E where
  mode b _ := mode s b
  arr := Arr R M s
  wait := Wait R M s

theorem gen_full : fullOff (gen s m)=fullOff s := by unfold fullOff gen;omega
theorem gen_empty : emptyOff (gen s m)=emptyOff s := by unfold emptyOff gen;omega
theorem gen_index (hs : s<4) : gen s m/4=m := by unfold gen;omega
theorem gen_count : Loader.Index.parts (gen s m)=Loader.Index.parts s := by
  unfold Loader.Index.parts gen
  split_ifs <;> omega

theorem slots : (mode s true).slots = 1+Loader.Index.parts s := by
  simp only [mode,Loader.Index.parts,if_true]
  split <;> rfl

theorem update (hd : d≤Loader.Index.parts s) :
    (mode s true).upd d =
      if d=0 then .mb 1 (8192*(Loader.Index.parts s : Int)) else .mb 0 (-8192) := by
  simp only [mode,Loader.Index.parts,if_true] at hd ⊢
  split_ifs at hd ⊢ <;> interval_cases d <;> first | rfl | omega

end Lachesis.FA4SplitContext.Tile.KV
