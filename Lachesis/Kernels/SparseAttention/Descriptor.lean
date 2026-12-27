import Kernels.SparseAttention.Layout

/-!
# Instruction operands at the Tensor Core issuer

The two rotary instructions and the sixteen main instructions use the same
descriptor words for Q copies (K4672–4781) and K (K4833–5099), at their
respective stages. PV alternates between two panels of output features,
each in four steps of sixteen (K5141–5222).
-/

namespace Lachesis.SparseAttention.Layout

variable {s i j e y h b u r z : Nat} {acc : Bool}

/-- The high fields at K4560,4714,4912. Low additions count 16-byte atoms. -/
def kWord (s i : Nat) :=
  if i < 2 then (2^64 - 9223301530671579136) + adr 196608 / 16 + 2*i
  else 4611756662049538048 + adr (65536*s) / 16 + 1024*((i-2)/4) + 2*((i-2)%4)

def pWord (i : Nat) := 70403108110336 + adr 221184 / 16 + 128*i
def vWord (s u i : Nat) := 4611756662083026944 + adr (65536*s) / 16 + 2048*u + 128*i

def kDesc (s i : Nat) : Desc :=
  if i < 2 then ⟨adr (196608 + 32*i), 16, 512, 0, 64⟩
  else ⟨adr (65536*s + 16384*((i-2)/4) + 32*((i-2)%4)), 16, 1024, 0, 128⟩
def pDesc (i : Nat) : Desc := ⟨adr (221184 + 2048*i), 1024, 128, 0, 0⟩
def vDesc (s u i : Nat) : Desc := ⟨adr (65536*s + 32768*u + 2048*i), 8192, 1024, 0, 128⟩

local instance : DecidableEq Desc := by
  intro x y
  cases x; cases y; exact decidable_of_iff _ (iff_of_eq (Desc.mk.injEq ..)).symm

theorem k_decode : ∀ s < 3, ∀ i < 18, Desc.of (kWord s i) = some (kDesc s i) := by decide +kernel
theorem p_decode : ∀ i < 4, Desc.of (pWord i) = some (pDesc i) := by decide +kernel
theorem v_decode : ∀ s < 3, ∀ u < 2, ∀ i < 4,
    Desc.of (vWord s u i) = some (vDesc s u i) := by decide +kernel

/-- K-major, each lane taking precisely the next feature of its half. -/
theorem k_at (hi : i < 18) (hr : r < 128) (hz : z < 16) :
    (kDesc s i).address false 2 r z =
      adr (kv s (r%64) (feature (r/64) (16*i+z)) 0) := by
  by_cases h : i < 2
  · rw [kDesc, ite_eq_left h, feature, ite_eq_left (by omega), kv, ite_eq_right (by omega)]
    have base : adr (196608 + 32*i) + 512*(r/8) + 64*(r%8) + 2*z =
        adr (196608 + 4096*((512 + 32*(r/64) + (16*i+z)-512)/32) +
          64*(r%64) + 2*((512 + 32*(r/64) + (16*i+z))%32) + 0) := by
      unfold adr; omega
    simp only [Desc.address, Bool.false_eq_true, ↓reduceIte, show ¬64 = 0 by decide, base]
    exact sw_adr (.inr rfl) _
  · rw [kDesc, ite_eq_right h, feature, ite_eq_right (by omega), kv, ite_eq_left (by omega)]
    let E := 128*((16*i+z-32)/64) + 64*(r/64) + (16*i+z-32)%64
    have base : adr (65536*s + 16384*((i-2)/4) + 32*((i-2)%4)) +
        1024*(r/8) + 128*(r%8) + 2*z =
        adr (65536*s + 8192*(E/64) + 128*(r%64) + 2*(E%64) + 0) := by
      unfold E adr; omega
    simp only [Desc.address, Bool.false_eq_true, ↓reduceIte, show ¬128 = 0 by decide, base]
    exact sw_adr (.inl rfl) _

/-- N-major B reads the same data by feature, contracting over positions. -/
theorem v_at (hu : u < 2) (hr : r < 256) :
    (vDesc s u i).address true 2 r z = adr (kv s (16*i+z) (256*u+r) 0) := by
  rw [kv, ite_eq_left (by omega)]
  have base : adr (65536*s + 32768*u + 2048*i) + 2*(r%(128/2)) +
      8192*(r/(128/2)) + 128*(z%8) + 1024*(z/8) =
      adr (65536*s + 8192*((256*u+r)/64) + 128*(16*i+z) + 2*((256*u+r)%64) + 0) := by
    unfold adr; omega
  simp only [vDesc, Desc.address, ↓reduceIte, show ¬128 = 0 by decide, base]
  exact sw_adr (.inl rfl) _

theorem p_at (i h z : Nat) : (pDesc i).address false 2 h z = adr (p h (16*i+z) 0) := by
  simp only [pDesc, Desc.address, Bool.false_eq_true, ↓reduceIte, p, adr]
  omega

/-- Q copies take a word at a time from the same feature order. -/
theorem cp_at (hi : i < 18) (hr : r < 128) (hz : z < 8) :
    (kDesc s i).address false 4 r z =
      adr (kv s (r%64) (feature (r/64) (16*i+2*z)) 0) := by
  rw [← k_at hi hr (by omega)]
  unfold kDesc
  split <;> simp only [Desc.address, Bool.false_eq_true, ↓reduceIte, show ¬64 = 0 by decide,
    show ¬128 = 0 by decide, show 4*z = 2*(2*z) by omega]

theorem cp_byte (_hz : z < 8) (hy : y < 4) :
    kv s (r%64) (feature (r/64) (16*i+2*z)) 0 + y =
      kv s (r%64) (feature (r/64) (16*i+2*z+y/2)) (y%2) := by
  have ev : feature (r/64) (16*i+2*z) % 2 = 0 := by unfold feature; split <;> omega
  rw [kv_byte (Nat.mod_lt _ (by decide : 0 < 2))]
  rcases show y/2 = 0 ∨ y/2 = 1 by omega with h | h
  · rw [h, Nat.add_zero]; omega
  · have inc : feature (r/64) (16*i+2*z+1) = feature (r/64) (16*i+2*z) + 1 := by
      unfold feature; split <;> split <;> omega
    rw [h, inc, kv_pair ev]; omega

def qk (s i : Nat) : Mma :=
  { toIDesc := ⟨1,1,1,false,false,128,64,false⟩, kind := .wsF16, aTmem := true,
    d := 400, a := qCol i, b := kWord s i, accumulate := i != 0, masks := [] }

def pv (s u i : Nat) (acc : Bool) : Mma :=
  { toIDesc := ⟨1,1,1,false,true,256,64,false⟩, kind := .wsF16, aTmem := false,
    d := 128*u, a := pWord i, b := vWord s u i, accumulate := acc, masks := [] }

theorem qk_id : IDesc.of 69207184 = some (qk s i).toIDesc := rfl
theorem pv_id : IDesc.of 71369872 = some (pv s u i acc).toIDesc := rfl

theorem qk_ok (hi : i < 18) : (qk s i).ok 1 = true := by
  have := q_range hi
  simp [Mma.ok, qk, Mma.splitD, tmemLane, tmemCol, tmemCols, MmaKind.block]; omega

theorem pv_ok (hu : u < 2) : (pv s u i acc).ok 1 = true := by
  simp [Mma.ok, pv, Mma.splitD, tmemLane, tmemCol, tmemCols, MmaKind.block]; omega

/-- The arithmetic key indexed by the model's computed K. -/
def wsKey : Numerics.Key := {core with k := MmaKind.wsF16.k}
theorem wsKey_eq : wsKey = core := by
  unfold wsKey
  rw [show MmaKind.wsF16.k = 16 by decide +kernel]
  rfl

theorem qk_arith : (qk s i).arith Env.b300 = some (Numerics.dot wsKey Numerics.blackwell) := by
  unfold Mma.arith; simp only [qk, wsKey, core]; rfl
theorem pv_arith : (pv s u i acc).arith Env.b300 = some (Numerics.dot wsKey Numerics.blackwell) := by
  unfold Mma.arith; simp only [pv, wsKey, core]; rfl

/-- The two score halves take different Tensor Memory lanes as their A rows. -/
theorem qk_place (hj : j < 64) :
    (qk s i).dAt h (j + 64*b) = (h + 64*b, j) ∧
    (qk s i).aRow h (j + 64*b) 1 = h + 64*b := by
  simp only [Mma.aRow, Mma.dAt, Mma.splitD, qk, beq_self_eq_true, Bool.or_true, ↓reduceIte, show 128/2 = 64 by decide]
  rw [show (j+64*b)/64 = b by omega, show (j+64*b)%64 = j by omega]; simp

/-- The two output halves use a common row of P. The lane is the one in
Spec.Finish, and the accumulator column is relative to the panel's D. -/
theorem pv_place :
    let x := pv s (e/256) i acc
    x.dAt h (e%256) = (h + 64*(e/128%2), e%128) ∧
    x.d + (x.dAt h (e%256)).2 = 128*(e/256) + e%128 ∧ x.aRow h (e%256) 1 = h := by
  simp only [Mma.aRow, Mma.dAt, Mma.splitD, pv, beq_self_eq_true, Bool.or_true, Bool.false_eq_true, ↓reduceIte, show 256/2 = 128 by decide]
  rw [show e%256/128 = e/128%2 by omega, show e%256%128 = e%128 by omega]; simp

end Lachesis.SparseAttention.Layout
