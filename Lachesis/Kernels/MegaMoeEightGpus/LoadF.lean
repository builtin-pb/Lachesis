import Kernels.MegaMoeEightGpus.StageC1

/-! # Where in the stages the matrix unit reads -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

/-- The matrix unit's copies of scales and its products, in the first and in the second of a turn's two steps. -/
def takeL : List (Nat × Nat) := [(2201, 0), (2207, 0), (2216, 0), (2223, 0), (2230, 0), (2236, 0), (2242, 0), (2300, 1), (2306, 1), (2315, 1), (2321, 1), (2327, 1), (2333, 1), (2339, 1)]

/-- Whether a term rests on the number of the turn's first stage. -/
def onTurn (p : Nat) (t : Term) : Bool := (varsOf (loosen (expand (maps p t) p 40 t) []).1 []).any (Nat.beq 129442)
def cpV (i : Nat) : Nat := (1024 + 219136 + 512 * i) / 16 + 70403103916032
def rowV (lo : Nat) (q : Nat) : Nat := cat 32 1073758272 ((1024 + lo + 32 * q) / 16)
/-- The operands of these lines name the stage of the step. -/
def takeOk (x : Nat × Nat) : Bool := Nat.ble 24 x.1 && Nat.blt x.1 6503 && match line x.1 with
  | (none, .tcCp sh _ _ b) => decide (sh = .s32x128b) && (rd (bankAt x.1) b).any fun t => onTurn x.1 t && tryAt x.1 t fun w r _ σ v => Nat.beq r 0 && Nat.beq w 6 &&
      let s := (σ 129442 + x.2) % 6
      bif Nat.beq x.1 2216 || Nat.beq x.1 2315 then Nat.beq v (cpV (12 + s)) else Nat.beq v (cpV (2 * s)) || Nat.beq v (cpV (2 * s + 1))
  | (none, .mma _ _ _ y _ b _ _ _ _) =>
      ((rd (bankAt x.1) y).any fun t => onTurn x.1 t && tryAt x.1 t fun w r _ σ v => Nat.beq r 0 && Nat.beq w 6 && (List.range 4).any fun q => Nat.beq v (rowV (120832 + 16384 * ((σ 129442 + x.2) % 6)) q)) &&
      (rd (bankAt x.1) b).any fun t => onTurn x.1 t && tryAt x.1 t fun _ _ _ σ v => (List.range 4).any fun q => Nat.beq v (rowV (47104 + 12288 * ((σ 129442 + x.2) % 6)) q)
  | _ => false
theorem takes_ok : (takeL.all takeOk) = true := by decide +kernel

/-- A matrix's descriptor by the quarter of its rows: rows of 128 bytes, one after another from place `lo` on, swizzled within them. -/
def rowsOk (lo : Nat) : Bool := Nat.beq (lo % 128) 0 && (List.range 4).all fun k => (Desc.of (rowV lo k)).any fun dc => Nat.beq dc.start (1024 + lo + 32 * k) && Nat.beq dc.stride 1024 && Nat.beq dc.swizzle 128
theorem stage_rows : ((List.range 6).all fun s => rowsOk (120832 + 16384 * s) && rowsOk (47104 + 12288 * s)) = true := by decide +kernel
/-- Row `r` lies in its 128 bytes, and byte `q` of a quarter at the same place among 16. -/
theorem row_at {lo k : Nat} (h : rowsOk lo = true) (hk : k < 4) : ∃ dc, Desc.of (rowV lo k) = some dc ∧ ∀ r, ∀ q < 32, 1024 + lo + 128 * r ≤ dc.address false 1 r q ∧ dc.address false 1 r q < 1024 + lo + 128 * r + 128 ∧ dc.address false 1 r q % 16 = q % 16 := by
  unfold rowsOk at h
  rw [Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨dc, h1, h2⟩ := (Option.any_eq_true _ _).1 (List.all_eq_true.1 h.2 k (List.mem_range.2 hk))
  simp only [Bool.and_eq_true, Nat.beq_eq] at h2
  obtain ⟨⟨h2, h3⟩, h4⟩ := h2
  refine ⟨dc, h1, fun r q hq => ?_⟩
  have e : dc.address false 1 r q = (1024 + lo + 128 * r + (32 * k + q)) ^^^ (((1024 + lo + 128 * r + (32 * k + q)) / 128 + 8 - dc.base) % 8 * 16) := by
    unfold Desc.address
    simp only [h2, h3, h4, Bool.false_eq_true, ite_false, show (128 : Nat) = 0 ↔ False by decide]
    rw [show 1024 + lo + 32 * k + 1024 * (r / 8) + 128 * (r % 8) + 1 * q = 1024 + lo + 128 * r + (32 * k + q) by omega, Nat.mul_comm 16]
  rw [e]
  have hz := Nat.mod_lt ((1024 + lo + 128 * r + (32 * k + q)) / 128 + 8 - dc.base) (show 0 < 8 by decide)
  generalize ((1024 + lo + 128 * r + (32 * k + q)) / 128 + 8 - dc.base) % 8 = z at hz ⊢
  have hz : z * 16 < 128 := by omega
  have h5 := xor_near (l := 1024 + lo + 128 * r + (32 * k + q)) hz
  have h6 := swizzle_16 (1024 + lo + 128 * r + (32 * k + q)) z
  omega
theorem stage_cps : ((List.range 18).all fun i => (Desc.of (cpV i)).any fun dc => CpShape.s32x128b.words.all fun (r, j) => Nat.ble (1024 + 219136 + 512 * i) (dc.address false 4 r j) && Nat.ble (dc.address false 4 r j + 4) (1024 + 219136 + 512 * i + 512)) = true := by decide +kernel
end Lachesis.MegaMoeEightGpus
