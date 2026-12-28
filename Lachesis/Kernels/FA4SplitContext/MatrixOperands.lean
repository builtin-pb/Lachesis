import Kernels.FA4SplitContext.MatrixLayout
import Kernels.FA4SplitContext.MatrixDesc

/-! # Shared operand bytes in reduction order

The two query planes after the first advance 128 rows each. K and V
have only 64 rows per plane. The same 128-byte swizzle acts in all
three cases. -/
namespace Lachesis.FA4SplitContext.Tile.Matrix
open Front
open Dispatch (Location)
open FA4Causal (spot swizzle xor_split mapM_flat)

def atByte (o rows r c y : Nat) := o + 128*rows*(c/64) + spot r (c%64) y

def operand (x m : Nat) (offset : Nat → Nat → Nat → Nat) :=
  (List.range m).flatMap fun r => (List.range 16).flatMap fun k =>
    (List.range 2).map fun y =>
      (some 1,Loc.byte "__dynamic_shmem__0" (some (x,none)) (offset r k y))

def qBytes (x u i : Nat) := operand x 128 fun r k => atByte (queries u) 128 r (16*i+k)
def kBytes (x st i : Nat) := operand x 64 fun r k => atByte (buffer st) 64 r (16*i+k)
def vBytes (x st i : Nat) := operand x 128 fun c k => atByte (buffer st) 64 (16*i+k) c

variable {e : Env Reg Location} {x u st i k y : Nat}

private theorem low (r c : Nat) (hy : y < 2) :
    spot r (c%64) y < 128*(r+1) := by
  unfold spot
  dsimp only
  rw [Nat.add_assoc,xor_split (by omega) (by omega)]
  have : (2*(c%64)+y) ^^^ (r%8*16) < 2^7 := Nat.xor_lt_two_pow (by omega) (by omega)
  omega

private theorem rows {o r step : Nat} (ho : o%1024 = 0) (hstep : step%1024 = 0)
    (hk : k < 16) (hy : y < 2) :
    (⟨1024+o+32*(i%4)+step*(i/4),16,1024,0,128⟩ : Desc).address false 2 r k + y =
      1024 + (o + step*((16*i+k)/64) + spot r ((16*i+k)%64) y) := by
  have eq : 1024+o+32*(i%4)+step*(i/4)+1024*(r/8)+128*(r%8)+2*k =
      1024+o+step*(i/4)+128*r+2*((16*i+k)%64) := by omega
  have al : (1024+o+step*(i/4))%1024 = 0 := by
    have : (step*(i/4))%1024 = 0 := by rw [Nat.mul_mod,hstep,zero_mul,Nat.zero_mod]
    omega
  simp only [Desc.address,show ¬ 128 = (0:Nat) by decide,Bool.false_eq_true,↓reduceIte]
  rw [eq,swizzle al (Nat.mod_lt _ (by decide)) hy,spot,show (16*i+k)/64 = i/4 by omega]
  dsimp only; omega

private theorem cols {o r : Nat} (ho : o%1024 = 0) (hy : y < 2) :
    (⟨1024+o+2048*i,8192,1024,0,128⟩ : Desc).address true 2 r k + y =
      1024 + atByte o 64 (16*i+k) r y := by
  have eq : 1024+o+2048*i+2*(r%64)+8192*(r/64)+128*(k%8)+1024*(k/8) =
      1024+o+8192*(r/64)+128*(16*i+k)+2*(r%64) := by omega
  simp only [Desc.address,show ¬ 128 = (0:Nat) by decide,Bool.false_eq_true,↓reduceIte]
  rw [eq,swizzle (by omega) (Nat.mod_lt _ (by decide)) hy,atByte,spot]
  dsimp only; omega

variable (d : Device e x)
include d

private theorem sharedOperand {m v : Nat} {dc : Desc} {tr : Bool} {f : Nat → Nat → Nat → Nat}
    (dec : Desc.of v = some dc)
    (addr : ∀ r < m, ∀ k < 16, ∀ y < 2,
      dc.address tr 2 r k + y = 1024 + f r k y ∧ f r k y < 232448) :
    shared_operand e .f16 v tr m (operand x m f) := by
  refine ⟨dc,dec,mapM_flat ?_⟩
  intro r hr k hk y hy
  obtain ⟨eq,lt⟩ := addr r (List.mem_range.mp hr) k (List.mem_range.mp hk) y (List.mem_range.mp hy)
  change e.locate (.sp .shared) 1 (dc.address tr 2 r k + y) = _
  rw [eq]
  exact d.loc _ lt

theorem readQ (hu : u < 2) (hi : i < 12) :
    shared_operand e .f16 (dQ u i) false 128 (qBytes x u i) := by
  refine sharedOperand d (decodeQ u hu i hi) fun r hr k hk y hy =>
    ⟨rows (by unfold queries; omega) (by decide) hk hy,?_⟩
  have := low r (16*i+k) hy
  unfold atByte queries
  omega

theorem readK (hs : st < 4) (hi : i < 12) :
    shared_operand e .f16 (dK st i) false 64 (kBytes x st i) := by
  refine sharedOperand d (decodeK st hs i hi) fun r hr k hk y hy =>
    ⟨rows (by unfold buffer; omega) (by decide) hk hy,?_⟩
  have := low r (16*i+k) hy
  unfold atByte buffer
  omega

theorem readV (hs : st < 4) (hi : i < 4) :
    shared_operand e .f16 (dV st i) true 128 (vBytes x st i) := by
  refine sharedOperand d (decodeV st hs i hi) fun r hr k hk y hy =>
    ⟨cols (by unfold buffer; omega) hy,?_⟩
  have := low (16*i+k) r hy
  unfold atByte buffer
  omega

end Lachesis.FA4SplitContext.Tile.Matrix
