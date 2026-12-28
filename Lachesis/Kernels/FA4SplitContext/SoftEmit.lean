import Kernels.FA4SplitContext.SoftForm
import Kernels.FA4SplitContext.SoftUnpack

/-! # Reverse the order of eight unpacks, then place the sixteen cells -/

namespace Lachesis.FA4SplitContext.Soft
set_option maxRecDepth 32768
set_option maxHeartbeats 2200000
open Front Flow Prepare Tile Partial.Read
open FA4Causal (fr)
open FA4Causal.V (cellOf)
open Corr.Fix (Below)
open Dispatch (Location)

variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {n m pc j q u : Nat} {tail : List (Entry Location)}
  {D : Transcript} {r : Regs} {g : Nat → Nat}

def place (t : S.Thread) (D : Transcript) (j pc u : Nat) :=
  let x := t.2.1.val
  let tid := t.2.2.val
  let off := 32+16*u
  part (S.prog.env t) pc (addr tid off) (rowCells x tid (stripe tid off) 16)
    (fun i => D.cell j (16*u+i))

noncomputable def emitted (q : Nat) (g : Nat → Nat) (i : Nat) :=
  cellOf (fun j => g (quad q j)) i

theorem emitted_small (q : Nat) (g : Nat → Nat) (i : Nat) : emitted q g i < 2^32 :=
  Nat.mod_lt _ (by decide)

private theorem find {z : Nat} (ks : List Nat) (hz : z ∈ ks) :
    (fr ks g ++ r).lookup z = some (g z) := by
  induction ks with
  | nil => contradiction
  | cons y ys ih =>
    change List.lookup z ((y,g y)::(fr ys g ++ r)) = _
    rw [List.lookup_cons]
    split
    next eq => rw [beq_iff_eq.mp eq]
    next neq => exact ih ((List.mem_cons.mp hz).resolve_left (by simpa using neq))

theorem emit (H : History c S p f a) (ht : t.1.val = 1) (hw : t.2.2.val < 256)
    (which : (pc=2862 ∧ q=2749) ∨ (pc=3199 ∧ q=3086))
    (half : u=0 ∨ u=1)
    (reg : r.lookup (if u=0 then 1671 else 1848) = some (addr t.2.2.val (32+16*u)))
    (small : Below (if pc=2862 then 2432 else 2865) (fr (packed q) g ++ r))
    (next : (∀ i < 16, emitted q g (16*u+i) = D.cell j (16*u+i)) →
      Walk (S.prog.env t) n (pc+13*u+9) (m+1) (fr (packed q) g ++ r) tail) :
    Walk (S.prog.env t) (n+9) (pc+13*u) m (fr (packed q) g ++ r)
      (place t D j (pc+13*u+8) u :: tail) := by
  have code := Tile.text H ht
  have hu : u<2 := by omega
  have cells := tensorCells (a:=stripe t.2.2.val (32+16*u)) (n:=16) ht (room hw (by omega))
  have bound : addr t.2.2.val (32+16*u) < 2^32 := addr_fits (by unfold stripe; have := inside hw; omega)
  let src := (if pc=2862 then 2354 else 2787)+56*u
  let dst := if u=0 then 1671 else 1848
  have site : layout (pc+13*u) src dst (if pc=2862 then 2432 else 2865) := by
    unfold layout src dst
    split_ifs <;> omega
  have keys : (List.range 8).all (fun i => quad q (8*u+i) == src+3*i) = true := by
    unfold src
    rcases which with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases half with rfl|rfl <;> decide +kernel
  have read (i : Nat) (hi : i < 8) :
      (fr (packed q) g ++ r).lookup (src+3*i) = some (g (quad q (8*u+i))) := by
    rw [← beq_iff_eq.mp (List.all_eq_true.mp keys i (List.mem_range.mpr hi))]
    exact find _ (List.mem_append.mpr (.inl
      (List.mem_map.mpr ⟨8*u+i,List.mem_range.mpr (by omega),rfl⟩)))
  refine unpack (Q:=fun i => g (quad q (8*u+i))) code site read ?_ bound cells small
    fun eq => next fun i hi => ?_
  · have clear : (fr (packed q) g).lookup dst = none := by
      unfold dst
      rcases which with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases half with rfl|rfl <;> rfl
    rw [List.lookup_append,clear]
    exact reg
  have step := eq i hi
  unfold emitted cellOf
  rw [show (16*u+i)/2=8*u+i/2 by omega,show (16*u+i)%2=i%2 by omega]
  exact step

end Lachesis.FA4SplitContext.Soft
