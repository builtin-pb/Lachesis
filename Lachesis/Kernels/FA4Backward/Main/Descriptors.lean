import Kernels.FA4Backward.Descriptor
import Kernels.FA4Backward.Text
import Kernels.FA4Causal.RulesMma

/-! # The shared descriptors of the paired products

Offsets `o` count bytes in the dynamic shared array. The even CTA
issues, with the array at 1024 in window zero. Each MMA takes sixteen
terms. In dQ, `q` selects one of the two groups of 128 keys and `i`
one of eight instructions within it. In all other products `i` runs
through the only group. The instruction comparisons below use PCs of
the decoded edited text.
-/

namespace Lachesis.Backward.Main
open FA4Causal (hiDesc descK nudge spot spot2 swizzle at_rows xor_split spot_lt)

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {o q i r z y : Nat}

theorem idesc_dq :
    IDesc.of 136414352 = some ⟨1,1,1,true,true,128,128,false⟩ := rfl

theorem idesc_kv :
    IDesc.of 270599312 = some ⟨1,1,1,false,true,128,256,false⟩ := rfl

theorem idesc_score :
    IDesc.of 270533776 = some ⟨1,1,1,false,false,128,256,false⟩ := rfl

/-! ## The two dQ loops -/

/-- Both loops start the descriptor register halfway into a group.
The additions on either side of that midpoint are signed. -/
def dqDelta (i : Nat) : Nat := ofInt 32 (128 * (i : Int) - 512)

def dqLow (o q : Nat) : Nat := (1024+o)/16 + 512 + 1024*q

def dqWord (o q i : Nat) : Nat :=
  AluOp.apply (.pack 32) [if i = 4 then dqLow o q
    else AluOp.apply (.add 32) [dqLow o q,dqDelta i],hiDesc]

/-- Descriptor preparation through issue, after the branch around the
nonleader lanes. There is no add in the middle instruction of a group.
The masked form supplies eight zeros. -/
theorem dq_text {loop : Nat} (hl : loop < 2) (hi : i < 8) :
    let pc := 1170 + 227*loop + 13*i - (if 4 < i then 2 else 0)
    let d := 877 + 159*loop + 12*i - (if 4 < i then 2 else 0)
    let a := if loop = 0 then 873 else 1029
    let b := if loop = 0 then 872 else 1030
    let en := if loop = 0 then 871 else 1032
    let s := if i = 0 then d+1 else d
    let u := if i = 4 then s+3 else s+5
    let id := d + (if i = 4 then 6 else 8) - 1
    let start : List (Guard Nat × Instr Nat) :=
      if i = 0 then [(none,.alu (.setp .ne 32 false) d [.reg en,.imm 4294967280])] else []
    let packs : List (Guard Nat × Instr Nat) :=
      if i = 4 then
        [(none,.alu .mov s [.imm hiDesc]),
         (none,.alu (.pack 32) (s+1) [.reg b,.reg s]),
         (none,.alu (.pack 32) (s+2) [.reg a,.reg s])]
      else
        [(none,.alu (.add 32) s [.reg b,.imm (dqDelta i)]),
         (none,.alu .mov (s+1) [.imm hiDesc]),
         (none,.alu (.pack 32) (s+2) [.reg s,.reg (s+1)]),
         (none,.alu (.add 32) (s+3) [.reg a,.imm (dqDelta i)]),
         (none,.alu (.pack 32) (s+4) [.reg (s+3),.reg (s+1)])]
    let pred : List (Guard Nat × Instr Nat) :=
      if i = 0 then [] else [(none,.alu .mov (u+1) [.imm 1])]
    ((List.range (if i = 4 then 8 else 10)).map fun j => backward.line (pc+j)) =
      start ++ packs ++ [(none,.alu .mov u [.imm 0])] ++ pred ++
      [(none,.alu .mov id [.imm 136414352]),
       (none,.alu .mov (id+1) [.imm 64]),
       (none,.mma .f16 (.reg (id+1)) 0 (.reg (u-1)) none
         (.reg (if i = 4 then s+1 else s+2)) (.reg id)
         (List.replicate 8 (.reg u)) none (.reg (if i = 0 then d else u+1)))] := by
  interval_cases loop <;> interval_cases i <;> rfl

/-- PCs 764–769, 991–992 or 1390–1391, then 1270–1271 or 1497–1498. -/
theorem dq_start (ho : o = 181248 ∨ o = 148480) :
    AluOp.apply (.add 32) [AluOp.apply (.and 32)
      [AluOp.apply (.shr 32 false) [AluOp.apply (.add 32) [1024,o],4],16320],512] =
        dqLow o 0 := by
  rcases ho with rfl | rfl <;> rfl

theorem dq_next (ho : o = 181248 ∨ o = 148480) (hq : q < 2) :
    AluOp.apply (.add 32) [dqLow o q,1024] = dqLow o (q+1) := by
  change (dqLow o q + 1024) % 2^32 = _
  unfold dqLow
  omega

/-- PCs 1170 and 1269–1274, or 1397 and 1496–1501. The backward
branch is taken once. Only the first group starts without C. -/
theorem dq_trip : ∀ q < 2,
    AluOp.apply (.setp .ne 32 false) [4294967280+8*q,4294967280] = q ∧
    AluOp.apply (.add 32) [4294967280+8*q,8] = (4294967280+8*(q+1)) % 2^32 ∧
    AluOp.apply (.add 32) [896+1024*q,1024] = 896+1024*(q+1) ∧
    AluOp.apply (.setp .ne 32 false) [896+1024*(q+1),2944] = 1-q := by decide +kernel

theorem dq_decode (ho : o = 181248 ∨ o = 148480) :
    ∀ q < 2, ∀ i < 8, Desc.of (dqWord o q i) =
      some ⟨1024+o+16384*q+2048*i,0,1024,0,128⟩ := by
  rcases ho with rfl | rfl <;> decide +kernel

/-! ## The two score-shaped products and dK, dV -/

/-- The 64 local rows of the score B use a half-sized feature slab. -/
def scoreBDelta (i : Nat) := 2*(i%4) + 512*(i/4)

/-- The first instruction uses the base half unchanged. Subsequent
instructions add their displacement to that same base. -/
def stepWord (lo delta i : Nat) :=
  AluOp.apply (.pack 32) [if i = 0 then lo else AluOp.apply (.add 32) [lo,delta],hiDesc]

theorem score_text {p d : Nat}
    (hs : p = 797 ∧ d = 680 ∨ p = 870 ∧ d = 720 ∨
          p = 1016 ∧ d = 805 ∨ p = 1119 ∧ d = 852) (hi : i < 8) :
    let pc := p+5*i
    let instr : Guard Nat × Instr Nat := (some (d,true),
      .mma .f16 (.reg (d+2)) 0 (.reg (d+7)) none (.reg (d+8)) (.reg (d+1))
        [] none (.imm (if i = 0 then 0 else 1)))
    backward.line (p-9) = (none,.alu .mov (d+1) [.imm 270533776]) ∧
    backward.line pc = instr ∧
    (if i = 0 then
      ((List.range 4).map fun j => backward.line (pc-5+j)) =
        [(none,.alu .mov (d+5) [.imm hiDesc]),
         (none,.alu .mov (d+6) [.imm hiDesc]),
         (none,.alu (.pack 32) (d+7) [.reg (d+3),.reg (d+5)]),
         (none,.alu (.pack 32) (d+8) [.reg (d+4),.reg (d+6)])]
    else
      ((List.range 4).map fun j => backward.line (pc-4+j)) =
        [(none,.alu (.add 32) (d+10) [.reg (d+3),.imm (nudge i)]),
         (none,.alu (.add 32) (d+11) [.reg (d+4),.imm (scoreBDelta i)]),
         (none,.alu (.pack 32) (d+7) [.reg (d+10),.reg (d+5)]),
         (none,.alu (.pack 32) (d+8) [.reg (d+11),.reg (d+6)])]) := by
  rcases hs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    interval_cases i <;> exact ⟨rfl,rfl,rfl⟩

theorem kv_text {p d : Nat}
    (hs : p = 929 ∧ d = 749 ∨ p = 1078 ∧ d = 836 ∨
          p = 1300 ∧ d = 980 ∨ p = 1354 ∧ d = 1009) (hi : i < 8) :
    let pc := p+3*i
    let en : Src Nat := if i ≠ 0 then .imm 1 else if p = 929 then .imm 0
      else if p = 1300 then .imm 1 else .reg (d+7)
    backward.line (p-7) = (none,.alu .mov (d+1) [.imm 270599312]) ∧
    backward.line pc = (some (d,true),.mma .f16 (.reg (d+2)) 0 (.reg (d+3))
      (some (8*i)) (.reg (d+6)) (.reg (d+1)) [] none en) ∧
    (if i = 0 then
      ((List.range 2).map fun j => backward.line (pc-3+j)) =
        [(none,.alu .mov (d+5) [.imm hiDesc]),
         (none,.alu (.pack 32) (d+6) [.reg (d+4),.reg (d+5)])]
    else
      ((List.range 2).map fun j => backward.line (pc-2+j)) =
        [(none,.alu (.add 32) (d+8) [.reg (d+4),.imm (128*i)]),
         (none,.alu (.pack 32) (d+6) [.reg (d+8),.reg (d+5)])]) := by
  rcases hs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    interval_cases i <;> exact ⟨rfl,rfl,rfl⟩

/-- PCs 776–783 and 848–855. -/
theorem score_start (ho : o = 17408 ∨ o = 50176 ∨ o = 1024 ∨ o = 115712) :
    AluOp.apply (.or 32) [AluOp.apply (.and 32)
      [AluOp.apply (.shr 32 false) [AluOp.apply (.add 32) [1024,o],4],32704],65536] =
        descK o := by
  rw [descK,FA4Causal.adr_eq]
  rcases ho with rfl | rfl | rfl | rfl <;> rfl

/-- PCs 914–916 and 981–983. -/
theorem kv_start (ho : o = 82944 ∨ o = 99328) :
    AluOp.apply (.and 32)
      [AluOp.apply (.shr 32 false) [AluOp.apply (.add 32) [1024,o],4],32704] =
        (1024+o)/16 := by
  rcases ho with rfl | rfl <;> rfl

theorem scoreA_decode (ho : o = 17408 ∨ o = 50176) :
    ∀ i < 8, Desc.of (stepWord (descK o) (nudge i) i) =
      some ⟨1024+o+32*(i%4)+16384*(i/4),16,1024,0,128⟩ := by
  rcases ho with rfl | rfl <;> decide +kernel

theorem scoreB_decode (ho : o = 1024 ∨ o = 115712) :
    ∀ i < 8, Desc.of (stepWord (descK o) (scoreBDelta i) i) =
      some ⟨1024+o+32*(i%4)+8192*(i/4),16,1024,0,128⟩ := by
  rcases ho with rfl | rfl <;> decide +kernel

theorem kv_decode (ho : o = 82944 ∨ o = 99328) :
    ∀ i < 8, Desc.of (stepWord ((1024+o)/16) (128*i) i) =
      some ⟨1024+o+2048*i,0,1024,0,128⟩ := by
  rcases ho with rfl | rfl <;> decide +kernel

/-! ## Address of every operand byte -/

/-- Byte `y` of term `z` of the local row or column `r` is at offset
`g r z y` in the dynamic array, inside the indicated tile. -/
def Mapped (word : Nat) (tr : Bool) (m base bytes : Nat) (g : Nat → Nat → Nat → Nat) : Prop :=
  ∃ dc, Desc.of word = some dc ∧ base + bytes ≤ 231424 ∧
    ∀ r < m, ∀ z < 16, ∀ y < 2, dc.address tr 2 r z + y = 1024 + g r z y ∧
      base ≤ g r z y ∧ g r z y < base + bytes

theorem spot_row {c : Nat} (hc : c < 64) (hy : y < 2) :
    128*r ≤ spot r c y ∧ spot r c y < 128*(r+1) := by
  unfold spot
  dsimp only
  rw [show 128*r+2*c+y = 128*r+(2*c+y) by omega, xor_split (by omega) (by omega)]
  have : (2*c+y) ^^^ r%8*16 < 2^7 := Nat.xor_lt_two_pow (by omega) (by omega)
  omega

/-- dQ A concatenates two 16384-byte tiles. Row `128*q+u` is
byte-for-byte the row `u` of the copy from rank `q`. -/
theorem spot_group {u c : Nat} (hc : c < 64) (hy : y < 2) :
    spot (128*q+u) c y = 16384*q + spot u c y := by
  simp only [spot]
  rw [show (128*q+u)%8 = u%8 by omega,
      show 128*(128*q+u)+2*c+y = 128*(128*q+u)+(2*c+y) by omega,
      show 128*u+2*c+y = 128*u+(2*c+y) by omega,
      xor_split (by omega) (by omega),xor_split (by omega) (by omega)]
  omega

/-- In all MN-major operands the local output coordinate fits in 64.
The descriptor's zero leading stride therefore never aliases a column. -/
theorem transposed {k : Nat} (ho : o%1024 = 0) (hr : r < 64) (hy : y < 2) :
    (⟨1024+o+2048*k,0,1024,0,128⟩ : Desc).address true 2 r z + y =
      1024 + (o + spot (16*k+z) r y) := by
  let a := 1024+o+2048*k + 2*(r%64) + 0*(r/64) + 128*(z%8) + 1024*(z/8)
  have e : (⟨1024+o+2048*k,0,1024,0,128⟩ : Desc).address true 2 r z =
      (a ^^^ (16*((a/128+8-0)%(128/16)))) := by simp [a,Desc.address]
  rw [e]
  rw [show a = 1024+o+128*(16*k+z)+2*r by unfold a; omega,
      swizzle (by omega) hr hy]
  simp only [spot,Nat.add_assoc]

/-- Both dQ operands. The key index is identical for the two operands
even when they reside in different CTAs. A's local coordinate is the
packed query within the unit's CTA, B's the feature within its CTA. -/
theorem dq_bytes (ho : o = 181248 ∨ o = 148480) (hq : q < 2) (hi : i < 8) :
    Mapped (dqWord o q i) true 64 (o+16384*q) 16384
      (fun r z y => o + spot (128*q+16*i+z) r y) := by
  refine ⟨_,dq_decode ho q hq i hi,by omega,fun r hr z hz y hy => ?_⟩
  dsimp only
  have h := spot_row (r := 128*q+16*i+z) hr hy
  refine ⟨?_,by omega,by omega⟩
  rw [show 1024+o+16384*q+2048*i = 1024+o+2048*(8*q+i) by omega,
      transposed (by omega) hr hy,show 16*(8*q+i) = 128*q+16*i by omega]

/-- B in dK and dV. The rows are the packed queries. -/
theorem kv_bytes (ho : o = 82944 ∨ o = 99328) (hi : i < 8) :
    Mapped (stepWord ((1024+o)/16) (128*i) i) true 64 o 16384
      (fun r z y => o + spot (16*i+z) r y) := by
  refine ⟨_,kv_decode ho i hi,by omega,fun r hr z hz y hy => ?_⟩
  dsimp only
  have h := spot_lt (R := 16*i+z) (by omega) hr hy
  exact ⟨transposed (by omega) hr hy,by omega,by omega⟩

/-- A in the two scores. These have the forward pass's row layout. -/
theorem scoreA_bytes (ho : o = 17408 ∨ o = 50176) (hi : i < 8) :
    Mapped (stepWord (descK o) (nudge i) i) false 128 o 32768
      (fun r z y => spot2 o r (16*i+z) y) := by
  refine ⟨_,scoreA_decode ho i hi,by omega,fun r hr z hz y hy => ?_⟩
  dsimp only
  have h := spot_lt (c := (16*i+z)%64) hr (Nat.mod_lt _ (by decide)) hy
  refine ⟨at_rows (by omega) hz hy,?_⟩
  unfold spot2
  omega

/-- B in the two scores. Each rank holds just 64 packed queries. -/
theorem scoreB_bytes (ho : o = 1024 ∨ o = 115712) (hi : i < 8) :
    Mapped (stepWord (descK o) (scoreBDelta i) i) false 64 o 16384
      (fun r z y => o + 8192*((16*i+z)/64) + spot r ((16*i+z)%64) y) := by
  refine ⟨_,scoreB_decode ho i hi,by omega,fun r hr z hz y hy => ?_⟩
  dsimp only
  have hc := Nat.mod_lt (16*i+z) (by decide : 0 < 64)
  have h := spot_row (r := r) hc hy
  refine ⟨?_,by omega,by omega⟩
  let a := 1024+o+32*(i%4)+8192*(i/4) + 1024*(r/8) + 128*(r%8) + 2*z
  change (a ^^^ (16*((a/128+8-0)%(128/16)))) + y = _
  rw [show a = 1024+o+8192*((16*i+z)/64)+128*r+2*((16*i+z)%64) by unfold a; omega,
      swizzle (by omega) hc hy]
  simp only [spot,Nat.add_assoc]

/-- Bases of all eight shared matrices, before the broadcasts or the
two dQ loops. Register 32 holds the dynamic array's address. -/
theorem base_text {p d : Nat}
    (hs : p = 764 ∧ d = 655 ∧ o = 181248 ∨ p = 767 ∧ d = 658 ∧ o = 148480 ∨
          p = 776 ∧ d = 665 ∧ o = 17408  ∨ p = 780 ∧ d = 669 ∧ o = 1024 ∨
          p = 848 ∧ d = 704 ∧ o = 50176  ∨ p = 852 ∧ d = 708 ∧ o = 115712 ∨
          p = 914 ∧ d = 738 ∧ o = 82944 ∨ p = 981 ∧ d = 787 ∧ o = 99328) :
    let flag := 776 ≤ p ∧ p ≤ 852
    ((List.range (if flag then 4 else 3)).map fun j => backward.line (p+j)) =
      [(none,.alu (.add 32) d [.reg 32,.imm o]),
       (none,.alu (.shr 32 false) (d+1) [.reg d,.imm 4]),
       (none,.alu (.and 32) (d+2) [.reg (d+1),.imm (if p < 776 then 16320 else 32704)])] ++
      (if flag then [(none,.alu (.or 32) (d+3) [.reg (d+2),.imm 65536])] else []) := by
  rcases hs with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> rfl

/-- The increments after the last instruction of each dQ group. -/
theorem dq_loop_text {loop : Nat} (hl : loop < 2) :
    let a := if loop = 0 then 873 else 1029
    let b := if loop = 0 then 872 else 1030
    let count := if loop = 0 then 870 else 1031
    let test := if loop = 0 then 871 else 1032
    let cont := 968+159*loop
    ((List.range 6).map fun j => backward.line (1269+227*loop+j)) =
      [(none,.alu (.add 32) count [.reg count,.imm 1024]),
       (none,.alu (.add 32) a [.reg a,.imm 1024]),
       (none,.alu (.add 32) b [.reg b,.imm 1024]),
       (none,.alu (.add 32) test [.reg test,.imm 8]),
       (none,.alu (.setp .ne 32 false) cont [.reg count,.imm 2944]),
       (some (cont,true),.bra (1167+227*loop))] := by
  interval_cases loop <;> rfl

end Lachesis.Backward.Main
