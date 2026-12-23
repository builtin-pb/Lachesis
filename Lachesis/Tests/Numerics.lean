import Model.Numerics

/-!
# The measured MMA arithmetic, decided on the records (`Tests/Numerics`)

Each theorem decides one record's fixed computations: the inputs from its source, D's bits from its output (mma-sync-edges' from the H200's batch-8 output, the B300's being lost; its README says every probe matched). Random campaigns (T032b, T087, T091, T106, T058's counts) print no cells, so they enter only as the paths' basis. The A100's (`sm_80`, MMA-Sim's Ampere parameters) are decided beside the B300's on the inputs where they differ.

Every plausible wrong reading fails one of these vectors: a window of 24 bits (T324, mma-sync-edges) or 26 (T212, T263, T298), an exact sum, renormalized products (T058's cells), `.f32` to nearest (T020), `.f16` toward zero (T298, T945), a saturating overflow (T017, T020), a kept negative zero (T058), a subnormal C at its own exponent (T212, T263, T298), flushed subnormal operands, rounded `.tf32` bits (mma-sync-edges), E4M3 read as IEEE (T324), a floor at the minimum normal exponent (T212, T263, T298); for block-scaled MMAs (T1574's fixed vectors; T1570's random cells enter only as the basis), a window of 24 or 26 bits for `.kind::mxf8f6f4`, of 34 or 36 for `.kind::mxf4nvf4`, and a signed UE4M3 scale. `nonfinite_any` separates a nonfinite operand or running value computed or refused from one giving any value. MMA-Sim's floors themselves (−133 and −21; Ampere's −132 and −20) no fixed vector decides: dropping them changes none of these.
-/

namespace Lachesis.Numerics.Test

open FloatLib.Floats.Formats.BinaryInterchange

/-- A key with one type for A and B and one for C and D, on the B300 unless named. -/
def key (i : Instr) (ab cd : Float.Fmt) (k : Nat) (arch : Nat := 103) : Key :=
  { instr := i, a := ab, b := ab, d := cd, k, arch }

/-- The integer element types: `.s8`, `.u8`, `.u4` (`Elt.int`). -/
def i8 : Elt := .int true 8
def u8 : Elt := .int false 8
def u4 : Elt := .int false 4

/-- K elements: the given slots, zero elsewhere. -/
def slots (k : Nat) (xs : List (Nat × Nat)) : List Nat := (List.range k).map fun i => (xs.lookup i).getD 0

/-- D's element on a measured path, with the scale codes `sa` and `sb` of a block-scaled one (`none` for a refused path or a malformed fixture, `some none` when the element is any value). -/
def eval (x : Key) (a b : List Nat) (c : Nat) (sa sb : List Nat := []) : Option (Option Nat) := do
  let arith ← x.check.toOption
  if ha : a.length = x.k then
    if hb : b.length = x.k then some (arith sa sb ⟨a, ha⟩ ⟨b, hb⟩ c) else none
  else none

#check_failure dot (key (.sync 16) Float.f16 Float.f32 16) blackwell [] [] [0x3c00] ⟨slots 16 [(0, 0x3c00)], operand_length⟩ 0
#check_failure dot (key (.sync 16) Float.f16 Float.f32 16) blackwell [] [] ⟨slots 16 [(0, 0x3c00)], operand_length⟩ [0x3c00] 0

theorem short_operand_vector_rejected :
    let x := key (.sync 16) Float.f16 Float.f32 16
    let one := [0x3c00]
    let row := slots 16 [(0, 0x3c00)]
    eval x one one 0 = none ∧ eval x one row 0 = none ∧ eval x row one 0 = none ∧
      eval x row row 0 = some (some 0x3f800000) ∧
      dot x blackwell [] [] ⟨row, operand_length⟩ ⟨row, operand_length⟩ 0 = some 0x3f800000 := by
  decide +kernel

/-- Whether each case `(A, B, C, D)` gives D. -/
def gives (x : Key) (cases : List (List Nat × List Nat × Nat × Nat)) : Bool :=
  cases.all fun (a, b, c, d) => eval x a b c == some (some d)

/-- Whether each case `(A, B, C)` gives any value. -/
def anyValue (x : Key) (cases : List (List Nat × List Nat × Nat)) : Bool :=
  cases.all fun (a, b, c) => eval x a b c == some none

/-- Whether each measured case `(A, B, C, D)` is admitted: given exactly, or a word of D's type where the element is any value. -/
def admits (x : Key) (cases : List (List Nat × List Nat × Nat × Nat)) : Bool :=
  cases.all fun (a, b, c, d) => match eval x a b c with
    | some (some v) => v == d
    | some none => d < 2 ^ x.d.bits
    | none => false

/-! ## `mma.sync` (B300; the H200 in batch 8) -/

/-- T017 (m16n8k8 `.tf32`, `.f32` D): A 2^120, B ±2^7. Cancelling products ±2^127 drop C = 1 (V0, and V1's 70 sign arrangements); all positive they overflow to +∞ (V2); C = 2^127 survives them (V5); 2^100 terms beside 2^127 ones vanish (V6); eight 2^124 give 2^127 (V7); zeros give +0 (V3). -/
theorem t017 : gives (key (.sync 16) Float.tf32 Float.f32 8)
    (let A := List.replicate 8 0x7B800000
     let p := 0x43000000
     let m := 0xC3000000
     [(A, [p, p, m, m, p, p, m, m], 0x3f800000, 0), (A, List.replicate 8 p, 0x3f800000, 0x7f800000),
      (A, [p, p, m, m, p, p, m, m], 0x7f000000, 0x7f000000), (A, [p, p, m, m] ++ List.replicate 4 0x35800000, 0, 0),
      (A, List.replicate 8 0x41800000, 0, 0x7f000000), (List.replicate 8 0, List.replicate 8 0, 0, 0)] ++
     ((List.range 256).filter fun s => ((List.range 8).filter fun k => s / 2 ^ k % 2 == 1).length == 4).map fun s =>
       (A, (List.range 8).map fun k => if s / 2 ^ k % 2 == 1 then p else m, 0x3f800000, 0)) = true := by
  decide +kernel

/-- T017 V4 (m16n8k16 `.f16` D, all zero): no nonzero non-sign half. -/
theorem t017_v4 : (eval (key (.sync 16) Float.f16 Float.f16 16) (List.replicate 16 0) (List.replicate 16 0) 0).map (·.map (· % 0x8000)) = some (some 0) := by
  decide +kernel

/-- T020's cases: A's element at each listed slot, B's 1 there; `a` = 1.5·2^127 and `h` = 2^127, with their negations. -/
def t020 (k one a h na nh : Nat) : List (List Nat × List Nat × Nat × Nat) :=
  let c := fun (ts : List (Nat × Nat)) (cv d : Nat) => (slots k ts, slots k (ts.map fun t => (t.1, one)), cv, d)
  [c [(0, a), (1, a), (2, na), (3, na)] 0x3f800000 0, c [(0, a), (1, na), (2, a), (3, na)] 0x3f800000 0,
   c [(0, a), (4, a), (1, na), (5, na)] 0x3f800000 0, c [(6, a), (7, a), (0, na), (1, na)] 0x3f800000 0,
   c [(0, h), (1, h), (2, nh), (3, nh)] 0 0, c [(0, a), (1, a)] 0 0x7f800000, c [(0, na), (1, na)] 0 0xff800000,
   c [(0, h), (1, h)] 0 0x7f800000, c [(0, a)] 0x3f800000 0x7f400000, c [(0, a), (1, a)] 0xff400000 0x7f400000,
   c [(0, na), (1, a), (2, a), (3, na)] 0x7f400000 0x7f400000]

/-- T020 (m16n8k16 `.bf16` and m16n8k8 `.tf32`, `.f32` D): products near ±3·2^126 cancel without overflow and drop C = 1, also across K halves; same-sign sums overflow to ±∞; a large C survives; a sum of 2^128 − 2^103, nearest's midpoint, and 2^128 − 2^104 give the largest finite value. -/
theorem t020_bf16 : gives (key (.sync 16) Float.bf16 Float.f32 16)
    (t020 16 0x3F80 0x7F40 0x7F00 0xFF40 0xFF00 ++
     [(slots 16 [(0, 0x7F40), (8, 0x7F40), (1, 0xFF40), (9, 0xFF40)], slots 16 [(0, 0x3F80), (8, 0x3F80), (1, 0x3F80), (9, 0x3F80)], 0x3f800000, 0),
      ((List.range 16).map fun k => if k < 4 then 0x7F40 else if 12 ≤ k then 0xFF40 else 0,
       (List.range 16).map fun k => if k < 4 || 12 ≤ k then 0x3F80 else 0, 0x3f800000, 0)]) = true := by
  decide +kernel

theorem t020_tf32 : gives (key (.sync 16) Float.tf32 Float.f32 8)
    (t020 8 0x3F800000 0x7F400000 0x7F000000 0xFF400000 0xFF000000 ++
     [(slots 8 [(0, 0x7F000000), (1, 0x7EFFE000), (2, 0x797FE000), (3, 0x73C00000)], slots 8 [(0, 0x3F800000), (1, 0x3F800000), (2, 0x3F800000), (3, 0x3F800000)], 0, 0x7f7fffff),
      (slots 8 [(0, 0x7F000000), (1, 0x7EFFE000), (2, 0x797FE000), (3, 0x73800000)], slots 8 [(0, 0x3F800000), (1, 0x3F800000), (2, 0x3F800000), (3, 0x3F800000)], 0, 0x7f7fffff)]) = true := by
  decide +kernel

/-- T212 (m16n8k16 `.bf16`, `.f32` D): 16·1 + 1 = 17; a subnormal C kept beside zero products; sixteen products of 2^-152 survive a zero C (2 units) but vanish beside a subnormal C, up to the largest. -/
theorem t212 : gives (key (.sync 16) Float.bf16 Float.f32 16)
    (let t := List.replicate 16 0x1980
     [(List.replicate 16 0x3f80, List.replicate 16 0x3f80, 0x3f800000, 0x41880000), (List.replicate 16 0, List.replicate 16 0, 1, 1),
      (t, t, 0, 2)] ++ [1, 2, 3, 0x10, 0x7fffff].map fun c => (t, t, c, c)) = true := by
  decide +kernel

/-- T263 (m16n8k8 `.tf32`, `.f32` D): eight products of 2^-152 vanish beside a subnormal C, sum to one unit with C = 0; a subnormal C kept beside zero products. -/
theorem t263 : gives (key (.sync 16) Float.tf32 Float.f32 8)
    (let t := List.replicate 8 0x19800000
     [(t, t, 2, 2), (t, t, 4, 4), (t, t, 0, 1), (List.replicate 8 0, List.replicate 8 0, 2, 2)]) = true := by
  decide +kernel

/-- T298 (m16n8k16 `.f16` D, as in CUTLASS's Ampere stream-K GEMM, among the kernels studied), on the B300 and the A100 (L1205): with a subnormal C (0x01fe) a 2^-40 residual of normal products is dropped, either sign, leaving the tie C + 2^-25 to round to even; a normal C drops it too; with C = 0 it reaches the rounding (0x0001). On the A100 the subnormal C enters the first half at −14. -/
theorem t298 :
    let a := slots 16 [(0, 0x0c00), (1, 0x0c01), (2, 0x0c00)]
    let b := slots 16 [(0, 0x0800), (1, 0x1c01), (2, 0x9c02)]
    let cases := [(slots 16 [(0, 0x0c00)], slots 16 [(0, 0x0800)], 0x01fe, 0x01fe), (a, b, 0x01fe, 0x01fe),
      (a, [0x8800, 0x9c01, 0x1c02] ++ List.replicate 13 0x8000, 0x01fe, 0x01fe), (a, b, 0x0400, 0x0400), (a, b, 0, 0x0001)]
    gives (key (.sync 16) Float.f16 Float.f16 16) cases && gives (key (.sync 16) Float.f16 Float.f16 16 80) cases = true := by
  decide +kernel

/-- T945 (the same form, six hand-derived cells): one pass, then nearest even, wherever the 2^-12 products sit (the A100 gives 0x3C00 for V3 and V5). -/
theorem t945 : gives (key (.sync 16) Float.f16 Float.f16 16)
    (let t := fun (ks : List Nat) => slots 16 (ks.map fun k => (k, 0x2400))
     [(t [], t [], 0x3C00, 0x3C00), (slots 16 [(13, 0x4000)], slots 16 [(13, 0x4200)], 0, 0x4600)] ++
     [[0, 1, 2], [0, 1, 8], [8, 9, 10], [0, 8, 9]].map fun ks => (t ks, t ks, 0x3C00, 0x3C01)) = true := by
  decide +kernel

/-- mma-sync-edges, probes 0–13: `.f16` D rounds to nearest even (0–1), within a 25-bit window (2) and not beyond (3), overflows to +∞ (4), keeps a subnormal result (5); subnormal `.f16`, `.bf16` and `.tf32` operands are kept at their minimum normal exponent (6–9); a `.tf32` register's low 13 bits are ignored (10–13). The `cvt.rna.tf32.f32` results fed back times 1 return themselves. -/
theorem edges_f16 : gives (key (.sync 16) Float.f16 Float.f16 16)
    [(slots 16 [(3, 0x2a00)], slots 16 [(3, 0x2400)], 0x3c00, 0x3c01), (slots 16 [(3, 0xaa00)], slots 16 [(3, 0x2400)], 0xbc00, 0xbc01),
     (slots 16 [(2, 0x3c00), (9, 0x0c00)], slots 16 [(2, 0x1000), (9, 0x0800)], 0x3c00, 0x3c01),
     (slots 16 [(2, 0x3c00), (9, 0x0800)], slots 16 [(2, 0x1000), (9, 0x0800)], 0x3c00, 0x3c00),
     (List.replicate 16 0x5c00, List.replicate 16 0x5c00, 0, 0x7c00), (slots 16 [(5, 0x0a00)], slots 16 [(5, 0x0c00)], 0, 0x0001)] = true := by
  decide +kernel

theorem edges_f32 : gives (key (.sync 16) Float.f16 Float.f32 16)
      [(slots 16 [(0, 0x0010)], slots 16 [(0, 0x7800)], 0, 0x3d000000),
       (slots 16 [(1, 0x0001), (6, 0x0e00)], slots 16 [(1, 0x7800), (6, 0x0c00)], 0, 0x3b000100)] &&
    gives (key (.sync 16) Float.bf16 Float.f32 16) [(slots 16 [(4, 0x0008), (11, 0x32C0)], slots 16 [(4, 0x7180), (11, 0x3300)], 0, 0x30800004)] &&
    gives (key (.sync 16) Float.tf32 Float.f32 8)
      ([(slots 8 [(2, 0x00080000), (5, 0x32C00000)], slots 8 [(2, 0x71800000), (5, 0x33000000)], 0, 0x30800004),
        (slots 8 [(1, 0x3f801008)], slots 8 [(1, 0x3f800000)], 0, 0x3f800000), (slots 8 [(1, 0x3f801000)], slots 8 [(1, 0x3f800000)], 0, 0x3f800000),
        (slots 8 [(6, 0x3f800000)], slots 8 [(6, 0x3f801008)], 0, 0x3f800000), (slots 8 [(1, 0xbf801008)], slots 8 [(1, 0x3f800000)], 0, 0xbf800000)] ++
       [0x3f802000, 0x3f800000, 0xbf802000, 0x00080000].map fun x => (slots 8 [(0, x)], slots 8 [(0, 0x3f800000)], 0, x)) = true := by
  decide +kernel

/-- T058's eight printed `.f16`-D cells (the "tiny" distribution): a negative sum rounding to zero is +0, where MMA-Sim's own code gives −0. -/
theorem t058_zero_sign : gives (key (.sync 16) Float.f16 Float.f16 16)
    [([0x9a64, 0x1bec, 0x95e9, 0x16c7, 0x0581, 0x0000, 0x0660, 0x192f, 0x1c56, 0x114c, 0x1ed3, 0x1ef4, 0x0521, 0x0ea2, 0x1c15, 0x9997],
      [0x9333, 0x8eab, 0x1ab3, 0x1500, 0x9199, 0x8f15, 0x0000, 0x1cfb, 0x8c7c, 0x12df, 0x0938, 0x9121, 0x097a, 0x1b87, 0x9fae, 0x8b62], 0x015e, 0),
     ([0x8d26, 0x1c07, 0x8cf4, 0x8824, 0x93d9, 0x128c, 0x1b6f, 0x0bd4, 0x08c9, 0x8f3a, 0x15e9, 0x8d7a, 0x1efa, 0x90d2, 0x859d, 0x0816],
      [0x10a5, 0x1308, 0x0f58, 0x9011, 0x1cca, 0x8ef8, 0x0f21, 0x0640, 0x178a, 0x8000, 0x0718, 0x0000, 0x8abd, 0x88c8, 0x139a, 0x9df5], 0x001e, 0),
     ([0x0537, 0x85f5, 0x8bf3, 0x0000, 0x9d72, 0x8539, 0x87fa, 0x8abb, 0x8ebc, 0x0950, 0x946b, 0x8000, 0x8578, 0x9cd8, 0x994a, 0x95e2],
      [0x901d, 0x9be7, 0x95a9, 0x9aed, 0x9957, 0x9c9a, 0x1629, 0x1672, 0x13ac, 0x8709, 0x1296, 0x96a9, 0x1001, 0x937b, 0x96eb, 0x9c75], 0x81d6, 0),
     ([0x8000, 0x8000, 0x123c, 0x95f2, 0x8a94, 0x0000, 0x08bf, 0x1089, 0x8a2e, 0x0000, 0x9d6b, 0x9694, 0x8866, 0x0eb2, 0x10ee, 0x8c19],
      [0x101c, 0x11fd, 0x09b1, 0x89ba, 0x141f, 0x8d6a, 0x98a8, 0x1e7a, 0x8ab9, 0x1600, 0x1301, 0x125d, 0x9385, 0x0a24, 0x1b85, 0x08f3], 0x8000, 0),
     ([0x0000, 0x1ee3, 0x088c, 0x0eff, 0x9ceb, 0x85b3, 0x8b17, 0x9698, 0x9e8a, 0x8f4e, 0x0fa0, 0x8493, 0x113c, 0x04f6, 0x13d4, 0x0000],
      [0x8aa2, 0x0c45, 0x1ca4, 0x9866, 0x130b, 0x0b3b, 0x0b31, 0x0000, 0x8fd2, 0x8b50, 0x0000, 0x99bb, 0x0e22, 0x0d1e, 0x92a3, 0x9752], 0x8002, 0),
     ([0x0965, 0x0777, 0x8db5, 0x88f8, 0x15f9, 0x900e, 0x0eff, 0x84d4, 0x186d, 0x067c, 0x1e81, 0x8fb8, 0x122b, 0x152e, 0x1c73, 0x8f99],
      [0x16c5, 0x1905, 0x1543, 0x8e86, 0x8532, 0x12be, 0x9d79, 0x9c88, 0x0c76, 0x8d7c, 0x0786, 0x09e4, 0x15ac, 0x1113, 0x8b0e, 0x8f77], 0x0000, 0),
     ([0x99e9, 0x85d1, 0x0918, 0x994d, 0x1f84, 0x1cf9, 0x8bd4, 0x9f01, 0x0000, 0x09ec, 0x06a6, 0x90d6, 0x88c4, 0x1fc2, 0x8bad, 0x0632],
      [0x1c8b, 0x9f6b, 0x08f6, 0x9e3a, 0x1ca8, 0x9dab, 0x131c, 0x173c, 0x9ce3, 0x0d70, 0x84bb, 0x0677, 0x9576, 0x0a8c, 0x9875, 0x8b8c], 0x0000, 0),
     ([0x9810, 0x1236, 0x0000, 0x8000, 0x0842, 0x1b24, 0x9d0f, 0x888e, 0x1884, 0x0d0c, 0x921a, 0x170f, 0x984a, 0x0000, 0x0f84, 0x8fb0],
      [0x0bb3, 0x9b21, 0x1f7e, 0x1655, 0x8000, 0x0000, 0x1eba, 0x8000, 0x05bf, 0x07df, 0x96f2, 0x8c4c, 0x8ea0, 0x89b6, 0x0c27, 0x09a2], 0x0234, 0)] = true := by
  decide +kernel

/-! ## `mma.sync` on the A100: Ampere's 24-bit K halves -/

/-- L1091's program 1 (t1, m16n8k16 `.f16`, `.f32` D): products −1 and 1.5·2^-25 beside C = 1 give +0 on the A100 (24 bits drop the small product) and 2^-25 on the B300 (25 bits keep its leading bit); t1c: across the halves (k3, k11) the A100 returns 1.5·2^-25 exactly, within the second half (k9, k12) +0. -/
theorem l1091_placement :
    gives (key (.sync 16) Float.f16 Float.f32 16 80)
      [(slots 16 [(0, 0xBC00), (1, 0x0A00)], slots 16 [(0, 0x3C00), (1, 0x0C00)], 0x3f800000, 0),
       (slots 16 [(3, 0xBC00), (11, 0x0A00)], slots 16 [(3, 0x3C00), (11, 0x0C00)], 0x3f800000, 0x33400000),
       (slots 16 [(9, 0xBC00), (12, 0x0A00)], slots 16 [(9, 0x3C00), (12, 0x0C00)], 0x3f800000, 0)] &&
    gives (key (.sync 16) Float.f16 Float.f32 16)
      [(slots 16 [(0, 0xBC00), (1, 0x0A00)], slots 16 [(0, 0x3C00), (1, 0x0C00)], 0x3f800000, 0x33000000)] = true := by
  decide +kernel

/-- The A100's window is 24 bits, from its printed cells (`hardware/a100-2026-11-04/out-k/t1c.txt`, `t1b.txt`; m16n8k16 `.f16`, `.f32` D, C = ±1 and products in the first half): 2.5·2^-25 beside C = 1 and −1 keeps 2·2^-25 (23 bits give 0); t1b's sweep keeps 14, 6, 2 and 0 units of 2^-25 of 15.99, 7.996, 3.998 and 1.999 (23 bits give 12, 4, 0, 0; 25 give 15, 7, 3, 1); a negative sum −1 − 1.75·2^-24 gives −1. With `l1091_placement` (1.5·2^-25 dropped, where 25 bits keep 2^-25) this fixes F = 24. T020's threshold rows on the A100 (`t020.txt:76–81`, m16n8k8 `.tf32`, all four products in the first half) decide rounding toward zero: a sum of 2^128 − 2^103 gives the largest finite value, where nearest gives +∞, and 2^128 − 2^104 gives it exactly. -/
theorem a100_window :
    gives (key (.sync 16) Float.tf32 Float.f32 8 80)
      [(slots 8 [(0, 0x7F000000), (1, 0x7EFFE000), (2, 0x797FE000), (3, 0x73C00000)], slots 8 [(0, 0x3F800000), (1, 0x3F800000), (2, 0x3F800000), (3, 0x3F800000)], 0, 0x7f7fffff),
       (slots 8 [(0, 0x7F000000), (1, 0x7EFFE000), (2, 0x797FE000), (3, 0x73800000)], slots 8 [(0, 0x3F800000), (1, 0x3F800000), (2, 0x3F800000), (3, 0x3F800000)], 0, 0x7f7fffff)] &&
    gives (key (.sync 16) Float.f16 Float.f32 16 80)
    [(slots 16 [(0, 0xBC00), (1, 0x0D00)], slots 16 [(0, 0x3C00), (1, 0x0C00)], 0x3f800000, 0x33800000),
     (slots 16 [(0, 0x8F00)], slots 16 [(0, 0x0C00)], 0xbf800000, 0xbf800000),
     (slots 16 [(0, 0xBC00), (1, 0x13FF)], slots 16 [(0, 0x3C00), (1, 0x1000)], 0x3f800000, 0x34E00000),
     (slots 16 [(0, 0xBC00), (1, 0x13FF)], slots 16 [(0, 0x3C00), (1, 0x0C00)], 0x3f800000, 0x34400000),
     (slots 16 [(0, 0xBC00), (1, 0x0FFF)], slots 16 [(0, 0x3C00), (1, 0x0C00)], 0x3f800000, 0x33800000),
     (slots 16 [(0, 0xBC00), (1, 0x0FFF)], slots 16 [(0, 0x3C00), (1, 0x0800)], 0x3f800000, 0)] = true := by
  decide +kernel

/-- T945 on the A100: `3C00 4600 3C01 3C00 3C01 3C00`, each half rounded to nearest even into `.f16` before the next, so three 2^-12 products in one half round up and split two and one, or one and two, they do not. -/
theorem t945_a100 : gives (key (.sync 16) Float.f16 Float.f16 16 80)
    (let t := fun (ks : List Nat) => slots 16 (ks.map fun k => (k, 0x2400))
     [(t [], t [], 0x3C00, 0x3C00), (slots 16 [(13, 0x4000)], slots 16 [(13, 0x4200)], 0, 0x4600),
      (t [0, 1, 2], t [0, 1, 2], 0x3C00, 0x3C01), (t [0, 1, 8], t [0, 1, 8], 0x3C00, 0x3C00),
      (t [8, 9, 10], t [8, 9, 10], 0x3C00, 0x3C01), (t [0, 8, 9], t [0, 8, 9], 0x3C00, 0x3C00)]) = true := by
  decide +kernel

/-- T017 V1 on the A100 (m16n8k8 `.tf32`, halves k0–3 and k4–7): an arrangement whose first half holds two of each sign gives +0; any other overflows that half to an infinity, a nonfinite running value entering the second half, so D is any value (D37), which admits the infinity of that half's sign the A100 returned. -/
theorem t017_a100 :
    let A := List.replicate 8 0x7B800000
    let arr := ((List.range 256).filter fun s => ((List.range 8).filter fun k => s / 2 ^ k % 2 == 1).length == 4).map
      fun s => (s, (List.range 8).map fun k => if s / 2 ^ k % 2 == 1 then 0x43000000 else 0xC3000000)
    let balanced := fun (s : Nat) => ((List.range 4).filter fun k => s / 2 ^ k % 2 == 1).length == 2
    let up := fun (s : Nat) => 2 < ((List.range 4).filter fun k => s / 2 ^ k % 2 == 1).length
    gives (key (.sync 16) Float.tf32 Float.f32 8 80) ((arr.filter (balanced ·.1)).map fun (_, b) => (A, b, 0x3f800000, 0)) &&
    anyValue (key (.sync 16) Float.tf32 Float.f32 8 80) ((arr.filter (!balanced ·.1)).map fun (_, b) => (A, b, 0x3f800000)) &&
    admits (key (.sync 16) Float.tf32 Float.f32 8 80)
      ((arr.filter (!balanced ·.1)).map fun (s, b) => (A, b, 0x3f800000, if up s then 0x7f800000 else 0xff800000)) = true := by
  decide +kernel

/-! ## Nonfinite accumulators -/

/-- The five accumulators of T493 and R30 beside zero products, as measured: +0, 1, ±∞ kept, a NaN becoming 0x7fffffff; R30's predicate-clear row is C = +0. The nonfinite ones are any value (D37), which admits them. -/
def nonfinite : List (List Nat × List Nat × Nat × Nat) :=
  [(0, 0), (0x3f800000, 0x3f800000), (0x7f800000, 0x7f800000), (0xff800000, 0xff800000), (0x7fc00000, 0x7fffffff)].map
    fun (c, d) => (List.replicate 16 0, List.replicate 16 0, c, d)

/-- T493 (`mma.sync` m16n8k16 `.f16`, `.f32` D, on the B300 and the A100) and R30 (`tcgen05.mma` `kind::f16`, `.f16` and `.bf16`). -/
theorem t493_r30 : admits (key (.sync 16) Float.f16 Float.f32 16) nonfinite && admits (key (.sync 16) Float.f16 Float.f32 16 80) nonfinite && admits (key .tc Float.f16 Float.f32 16) nonfinite &&
    admits (key .tc Float.bf16 Float.f32 16) nonfinite && gives (key .tc Float.f16 Float.f32 16) (nonfinite.take 2) &&
    anyValue (key .tc Float.f16 Float.f32 16) ((nonfinite.drop 2).map fun (a, b, c, _) => (a, b, c)) = true := by
  decide +kernel

/-- An `.f16` accumulator overflowing within the A100's first K half from finite A, B and C: products 2^8 · 2^8 = 2^16 at k0 and k1 beside C = 1 round that half to +∞, a nonfinite running value entering the second half (beside its product at k10, or beside zero products), so D is any value (D37), where it was refused; on the B300's single chunk the same sum overflows to +∞, computed. With 2^7 operands neither machine overflows: 32769 rounds to 32768 in the first half and the second half's 16384 gives 49152. -/
theorem f16_half_overflow :
    let big := slots 16 [(0, 0x5C00), (1, 0x5C00), (10, 0x5C00)]
    let firstHalf := slots 16 [(0, 0x5C00), (1, 0x5C00)]
    let small := slots 16 [(0, 0x5800), (1, 0x5800), (10, 0x5800)]
    anyValue (key (.sync 16) Float.f16 Float.f16 16 80) [(big, big, 0x3C00), (firstHalf, firstHalf, 0x3C00)] &&
    gives (key (.sync 16) Float.f16 Float.f16 16) [(big, big, 0x3C00, 0x7C00)] &&
    gives (key (.sync 16) Float.f16 Float.f16 16 80) [(small, small, 0x3C00, 0x7A00)] && gives (key (.sync 16) Float.f16 Float.f16 16) [(small, small, 0x3C00, 0x7A00)] = true := by
  decide +kernel

/-! ## `tcgen05.mma` `kind::f8f6f4` (B300) -/

/-- T324 (E4M3, `.f32` D, K = 32), its fixed campaigns: ±256·256 cancel and drop both C = 1 and a 2^-18 product (0), keep a 2^-9 product (1), drop C = 2^-149 to +0 (2); zero products return C (5). E4M3's exponent 15 is a number (256), not a special. -/
theorem t324 : gives (key .tc Float.e4m3 Float.f32 32)
    ([(slots 32 [(0, 0x78), (1, 0xf8), (2, 1)], slots 32 [(0, 0x78), (1, 0x78), (2, 1)], 0x3f800000, 0x3f800000),
      (slots 32 [(0, 0x78), (1, 0xf8), (2, 1)], slots 32 [(0, 0x78), (1, 0x78), (2, 0x38)], 0, 0x3b000000),
      (slots 32 [(0, 0x78), (1, 0xf8)], slots 32 [(0, 0x78), (1, 0x78), (2, 1)], 1, 0)] ++
     [0xc0400000, 0xc0000000, 0xbf800000, 0, 0x3f800000, 0x40000000, 0x40400000].map
       fun c => (List.replicate 32 0, List.replicate 32 0, c, c)) = true := by
  decide +kernel

/-- `kind::f8f6f4` with E5M2 (`.f32` D, K = 32). T1576's subnormal vector (both ptxas): 2^-16 · 2^-16 anchors the window at its raw exponent −28, so C = 2^-55 is truncated (2^-32; the product's leading bit, −32, would keep it). The window is 25 bits, which T1576's random campaign separated from 24 and 26: 32 products of 2^-5 survive beside C = 2^20 (2^20 + 1) and those of 2^-6 do not. `0x7c` (exponent 31, zero mantissa) is an infinity, so a product with it makes D any value (D37). -/
theorem t1576 :
    gives (key .tc Float.e5m2 Float.f32 32)
      [(slots 32 [(0, 1)], slots 32 [(0, 1)], 0x24000000, 0x2f800000),
       (List.replicate 32 0x3c, List.replicate 32 0x28, 0x49800000, 0x49800008),
       (List.replicate 32 0x3c, List.replicate 32 0x24, 0x49800000, 0x49800000)] &&
    anyValue (key .tc Float.e5m2 Float.f32 32) [(slots 32 [(0, 0x7c)], slots 32 [(0, 0x3c)], 0)] = true := by
  decide +kernel

/-! ## Block-scaled `tcgen05.mma` (B300) -/

/-- A block-scaled key into `.f32`: elements `ab`, K = `k`, a scale of format `s` per `block` elements. -/
def scaled (ab : Float.Fmt) (k : Nat) (s : Float.Scale) (block : Nat) (arch : Nat := 103) : Key :=
  { key .tc ab Float.f32 k arch with scale := some (s, block) }

/-- `.kind::mxf8f6f4` (E4M3, a UE8M0 scale per 32) and `.kind::mxf4nvf4.block16` (E2M1, a UE4M3 scale per 16). -/
def mx8 : Key := scaled Float.e4m3 32 .ue8m0 32
def nv4 : Key := scaled Float.e2m1 64 .ue4m3 16

/-- `.kind::mxf4` (E2M1, a UE8M0 scale per 32) and `.kind::mxf4nvf4.block16` with UE8M0 scales. -/
def mxf4 : Key := scaled Float.e2m1 64 .ue8m0 32
def nv4u : Key := scaled Float.e2m1 64 .ue8m0 16

/-- D's element under other parameters `p` (`dot`). -/
def under (x : Key) (p : Arch) (a b sa sb : List Nat) (c : Nat) : Option Nat :=
  if ha : a.length = x.k then if hb : b.length = x.k then dot x p sa sb ⟨a, ha⟩ ⟨b, hb⟩ c else none else none

/-- Whether each case `(A, B, scale_A, scale_B, C, D)` gives D. -/
def givesS (x : Key) (cases : List (List Nat × List Nat × List Nat × List Nat × Nat × Nat)) : Bool :=
  cases.all fun (a, b, sa, sb, c, d) => eval x a b c sa sb == some (some d)

def ones8 : List Nat := List.replicate 32 0x38
def ones8' : List Nat := List.replicate 32 2
def ones4 : List Nat := slots 64 ((List.range 16).map (·, 2))
def cancel : List Nat × List Nat × List Nat :=
  (slots 64 [(0, 7), (1, 7), (16, 3)], slots 64 [(0, 7), (1, 0xf), (16, 1)], [0x7e, 1, 0x38, 0x38])
def window35 : List Nat × List Nat × List Nat :=
  (slots 64 [(0, 2), (16, 3), (32, 2)], slots 64 [(0, 2), (16, 1), (32, 0xa)], [0x78, 1, 0x78, 0x38])

/-- T1574 (both ptxas), `.kind::mxf8f6f4`: scales 2^3 and 2^-10 on 32 unit products give 0.25; 32 products of 2^-5 survive beside C = 2^20 (2^20 + 1) and of 2^-6 do not; 2^-9 · 2^-9 under scales 2^60 · 2^60 gives 2^102. `.kind::mxf4nvf4`: group 0's 36 − 36 under scales 448 · 448 anchors the window, truncating group 1's 3 · 2^-20 to 2^-19; a UE4M3 scale's top bit set reads as unset (16, not −16); ±2^16 groups beside 3 · 2^-20 keep 2^-19. -/
theorem t1574 : givesS mx8
      [(ones8, ones8, [0x82], [0x75], 0, 0x3e800000), (ones8, ones8, [0x7d], [0x7c], 0x49800000, 0x49800008),
       (ones8, ones8, [0x7d], [0x7b], 0x49800000, 0x49800000), (slots 32 [(0, 1)], slots 32 [(0, 1)], [0xbb], [0xbb], 0, 0x72800000)] &&
    givesS nv4
      [(cancel.1, cancel.2.1, cancel.2.2, cancel.2.2, 0, 0x36000000), (ones4, ones4, [0xb8, 0x38, 0x38, 0x38], [0x38, 0x38, 0x38, 0x38], 0, 0x41800000),
       (window35.1, window35.2.1, window35.2.2, window35.2.2, 0, 0x36000000)] = true := by
  decide +kernel

/-- T1760 (both ptxas), `.kind::mxf8f6f4` with E2M1 for A, B or both: T1574's scales and window vectors, and the least subnormals (E2M1's 2^-1 at raw exponent 0) under scales 2^60 · 2^60. A 24- or a 26-bit window fails the second or the third as at E4M3. -/
theorem t1760 :
    let on := fun (a b : Elt) => { mx8 with a := a, b := b }
    let one := fun (e : Elt) => if e = .fl Float.e2m1 then ones8' else ones8
    let sub := slots 32 [(0, 1)]
    [((.fl Float.e2m1 : Elt), (.fl Float.e4m3 : Elt), 0x76800000), (.fl Float.e4m3, .fl Float.e2m1, 0x76800000), (.fl Float.e2m1, .fl Float.e2m1, 0x7a800000)].all
      fun (a, b, d) => givesS (on a b)
        [(one a, one b, [0x82], [0x75], 0, 0x3e800000), (one a, one b, [0x7d], [0x7c], 0x49800000, 0x49800008),
          (one a, one b, [0x7d], [0x7b], 0x49800000, 0x49800000), (sub, sub, [0xbb], [0xbb], 0, d)] &&
        under (on a b) { blackwell with F := 24 } (one a) (one b) [0x7d] [0x7c] 0x49800000 == some 0x49800000 &&
        under (on a b) { blackwell with F := 26 } (one a) (one b) [0x7d] [0x7b] 0x49800000 == some 0x49800004 := by
  decide +kernel

/-- T1574's wrong readings: `.kind::mxf8f6f4` with a 24-bit window drops the 2^-5 products and with 26 keeps the 2^-6 ones; `.kind::mxf4nvf4` with 34 bits drops 2^-19 and with 36 keeps 1.5 · 2^-19, on both vectors; a signed UE4M3 scale reads `0xb8` as −1. -/
theorem t1574_wrong :
    under mx8 { blackwell with F := 24 } ones8 ones8 [0x7d] [0x7c] 0x49800000 = some 0x49800000 ∧
    under mx8 { blackwell with F := 26 } ones8 ones8 [0x7d] [0x7b] 0x49800000 = some 0x49800004 ∧
    under nv4 { F := 34, chunk := 32, floor := fun _ => -139, group := some 16 } window35.1 window35.2.1 window35.2.2 window35.2.2 0 =
      some 0 ∧
    under nv4 { F := 36, chunk := 32, floor := fun _ => -139, group := some 16 } window35.1 window35.2.1 window35.2.2 window35.2.2 0 =
      some 0x36400000 ∧
    under nv4 { F := 36, chunk := 32, floor := fun _ => -139, group := some 16 } cancel.1 cancel.2.1 cancel.2.2 cancel.2.2 0 =
      some 0x36400000 ∧
    Float.Scale.decode .ue4m3 0xb8 = Float.Scale.decode .ue4m3 0x38 ∧ Float.Scale.decode .ue4m3 0xb8 ≠ Float.e4m3.decode 0xb8 := by
  decide +kernel

/-- T1574: a NaN scale (UE8M0 `0xff`, UE4M3 `0x7f`) gave `0x7fffffff`, which the model admits as any value (D37). -/
theorem t1574_nan_scale :
    eval mx8 ones8 ones8 0 [0xff] [0x7f] = some none ∧
    eval nv4 ones4 ones4 0 [0x7f, 0x38, 0x38, 0x38] [0x38, 0x38, 0x38, 0x38] = some none := by
  decide +kernel

/-- T1575 (both ptxas) and MMA-Sim's `gst_fdpa` (`fdpa.py:261–270`), `.kind::mxf4nvf4`: a group anchors the window at its scales' exponent unless its products or a scale are all zero. C = 1.5 · 2^-40 survives beside four groups of zero products, the first under scales 448 · 448, and beside 6 · 6 under a zero scale_A. Wrong readings separated: anchoring a group of zero products, or one under a zero scale, truncates C to 0. -/
theorem anchors : givesS nv4
    [(List.replicate 64 0, List.replicate 64 0, [0x7e, 0x38, 0x38, 0x38], [0x7e, 0x38, 0x38, 0x38], 0x2bc00000, 0x2bc00000),
     (slots 64 [(0, 7)], slots 64 [(0, 7)], [0, 0x38, 0x38, 0x38], [0x7e, 0x38, 0x38, 0x38], 0x2bc00000, 0x2bc00000)] = true := by
  decide +kernel

/-- T1621 (both ptxas), `.kind::mxf4` and `.kind::mxf4nvf4.block16` with UE8M0 scales (`gst_fdpa`, groups of 16): a window of 35 bits under scales 2^8 · 2^8 truncates 3 · 2^-20 to 2^-19, and with two such groups to 2^-18; a cancelled group anchors; scales 2^3 · 2^-10 (and 2^-127 · 2^127) multiply 16 unit products; a group of zero products under scales 2^23 leaves C = 1.5 · 2^-40. A NaN scale (`0xff`) gave `0x7fffffff`, any value (D37). -/
theorem t1621 :
    let w := (slots 64 [(0, 2), (16, 2), (32, 3)], slots 64 [(0, 2), (16, 0xa), (32, 1)])
    let h := (slots 64 [(0, 2), (16, 2), (32, 3), (48, 3)], slots 64 [(0, 2), (16, 0xa), (32, 1), (48, 1)])
    let c := (slots 64 [(0, 7), (1, 7), (32, 3)], slots 64 [(0, 7), (1, 0xf), (32, 1)])
    let u := slots 64 ((List.range 16).map (·, 2))
    givesS mxf4
      [(w.1, w.2, [0x87, 0x76], [0x87, 0x76], 0, 0x36000000), (h.1, h.2, [0x87, 0x76], [0x87, 0x76], 0, 0x36800000),
       (c.1, c.2, [0x87, 0x76], [0x87, 0x76], 0, 0x36000000), (u, u, [0x82, 0x7f], [0x75, 0x7f], 0, 0x3e000000),
       (u, u, [0x00, 0x7f], [0xfe, 0x7f], 0, 0x41800000),
       (List.replicate 64 0, List.replicate 64 0, [0x96, 0x96], [0x96, 0x96], 0x2bc00000, 0x2bc00000)] &&
    givesS nv4u
      [(w.1, w.2, [0x87, 0x87, 0x76, 0x76], [0x87, 0x87, 0x76, 0x76], 0, 0x36000000),
       (h.1, h.2, [0x87, 0x87, 0x76, 0x76], [0x87, 0x87, 0x76, 0x76], 0, 0x36800000),
       (u, u, [0x82, 0x82, 0x7f, 0x7f], [0x75, 0x75, 0x7f, 0x7f], 0, 0x3e000000)] &&
    eval mxf4 u u 0 [0xff, 0x7f] [0x7f, 0x7f] == some none &&
    under mxf4 { F := 35, chunk := 32, floor := fun _ => -139, group := some 32 } h.1 h.2 [0x87, 0x76] [0x87, 0x76] 0 ==
      some 0x36c00000 &&
    under mxf4 { F := 34, chunk := 32, floor := fun _ => -139, group := some 16 } w.1 w.2 [0x87, 0x76] [0x87, 0x76] 0 ==
      some 0 = true := by
  decide +kernel

/-! ## The B300's `tcgen05.mma.kind::tf32` and further `mma.sync` paths (T1620, T1622) -/

/-- T1620: `.kind::tf32` computes `mma.sync`'s `.tf32` function (MMA-Sim's, its low 13 bits ignored), here on T263's and T017's vectors. -/
theorem t1620 : gives (key .tc Float.tf32 Float.f32 8)
    (let t := List.replicate 8 0x19800000
     let p := 0x43000000
     let m := 0xC3000000
     [(t, t, 2, 2), (t, t, 0, 1), (List.replicate 8 0x7B800000, [p, p, m, m, p, p, m, m], 0x3f800000, 0),
      (List.replicate 8 0x7B800001, List.replicate 8 0x41800fff, 0, 0x7f000000)]) = true := by
  decide +kernel

/-- T1622, m16n8k8 at `.f16` and `.bf16`: eight products of 1.5 · 2^-17 beside C = 2^8 truncate to 2^-17 each (25-bit window), and 1.5 · 2^-17 beside cancelling 2^8 products truncates to 2^-17. -/
theorem t1622_k8 :
    let w := (List.replicate 8 0x1e00, List.replicate 8 0x1800)
    let c := (slots 8 [(0, 0x4c00), (1, 0xcc00), (2, 0x1e00)], slots 8 [(0, 0x4c00), (1, 0x4c00), (2, 0x1800)])
    gives (key (.sync 16) Float.f16 Float.f32 8) [(w.1, w.2, 0x43800000, 0x43800002), (c.1, c.2, 0, 0x37000000)] &&
    gives (key (.sync 16) Float.f16 Float.f16 8) [(w.1, w.2, 0x5c00, 0x5c00)] &&
    gives (key (.sync 16) Float.bf16 Float.f32 8)
      [(List.replicate 8 0x3bc0, List.replicate 8 0x3b00, 0x43800000, 0x43800002)] = true := by
  decide +kernel

/-- T1622, m16n8k32 E4M3 into `.f32` as ptxas compiles it (`fp8Sync`): C = 2^-40 beside a subnormal product 2^-18 survives (0x36800002; MMA-Sim's one window drops it); 32 products of 1.5 · 2^-17 beside C = 2^8 are kept whole (0x4380000c; 0x43800008 in one window); 1.5 · 2^-17 beside cancelling 2^8 products is kept (0x37400000; 0x37000000); 2^-1 and C = 1.5 · 2^-24 round to nearest even (0x3f000002); mixed E4M3 and E5M2 likewise. Into `.f16`, 1.5 · 2^-17 is kept beside cancelling products (0x00c0; 0x0080 in one window), and 2^8 · 2^8 overflows the first MMA to +∞, a running infinity that makes D any value (D37). -/
theorem t1622_fp8 :
    let sub := (slots 32 [(0, 0x01)], slots 32 [(0, 0x01)])
    let w := (List.replicate 32 0x03, List.replicate 32 0x01)
    let c := (slots 32 [(0, 0x58), (1, 0xd8), (2, 0x03)], slots 32 [(0, 0x58), (1, 0x58), (2, 0x01)])
    let big := (slots 32 [(0, 0x78)], slots 32 [(0, 0x01)])
    let x := key (.sync 16) Float.e4m3 Float.f32 32
    gives x [(sub.1, sub.2, 0x2b800000, 0x36800002), (w.1, w.2, 0x43800000, 0x4380000c), (c.1, c.2, 0, 0x37400000),
      (big.1, big.2, 0x33c00000, 0x3f000002)] &&
    gives (Key.sync Float.e4m3 Float.e5m2 Float.f32 16 32 false 103) [(w.1, List.replicate 32 0x18, 0x43800000, 0x4380000c)] &&
    gives (key (.sync 16) Float.e4m3 Float.f16 32) [(c.1, c.2, 0, 0x00c0)] &&
    anyValue (key (.sync 16) Float.e4m3 Float.f16 32) [(slots 32 [(0, 0x78)], slots 32 [(0, 0x78)], 0)] &&
    [(sub, 0x2b800000, 0x36800000), (w, 0x43800000, 0x43800008), (c, 0, 0x37000000), (big, 0x33c00000, 0x3f000000)].all
      fun ((a, b), c, d) => under x blackwell a b [] [] c == some d = true := by
  decide +kernel

/-- T1622 and PTX (S:34294–34299), integer `mma.sync` into `.s32`: 32 products of −128 · −128 beside C = 2^31 − 1 limit to it under `.satfinite` and wrap without; 255 (`.u8`) · −128 beside C = −2^31 likewise; the same bits read as `.s8` give −1 · −128; 64 products of −8 · −8 (`.s4`); 16 products of 1 and 16 of −1 beside C = 2^31 − 1 stay there under `.satfinite`. Wrong reading separated: the sum limited after each 16 bytes (0x7fffffef), which T1622's sum-order runs also rejected. -/
theorem t1622_int :
    let s4 : Elt := .int true 4
    let m := List.replicate 32 0x80
    gives (Key.sync i8 i8 s32 16 32 true 103) [(m, m, 0x7fffffff, 0x7fffffff)] &&
    gives (Key.sync i8 i8 s32 16 32 false 103) [(m, m, 0x7fffffff, 0x8007ffff)] &&
    gives (Key.sync u8 i8 s32 16 32 true 103) [(List.replicate 32 0xff, m, 0x80000000, 0x80000000)] &&
    gives (Key.sync u8 i8 s32 16 32 false 103) [(List.replicate 32 0xff, m, 0x80000000, 0x7ff01000)] &&
    gives (Key.sync i8 i8 s32 16 32 false 103) [(List.replicate 32 0xff, m, 0, 0x1000)] &&
    gives (Key.sync s4 s4 s32 16 64 true 103) [(List.replicate 64 8, List.replicate 64 8, 0x7fffffff, 0x7fffffff)] &&
    gives (Key.sync s4 s4 s32 16 64 false 103) [(List.replicate 64 8, List.replicate 64 8, 0x7fffffff, 0x80000fff)] &&
    gives (Key.sync i8 i8 s32 16 32 true 103)
      [(List.replicate 16 1 ++ List.replicate 16 0xff, List.replicate 32 1, 0x7fffffff, 0x7fffffff)] = true := by
  decide +kernel

/-- `tcgen05.mma`'s `.kind::i8` on `sm_100a` and `sm_110a` (S:44300–44306), unmeasured (ptxas builds it for no B300,
T1620), read as integer `mma.sync`'s rule (D15): `t1622_int`'s 8-bit vectors give its D, limited under the instruction
descriptor's bit 3 and wrapped without, `0xff` read as 255 under `.u8` and −1 under `.s8`. The last case is the reading's
open corner, the sum limited only at its end as T1622 found for `mma.sync`; limiting after each 16 bytes gives
0x7fffffef. -/
theorem tc_i8 :
    let tc (a b : Elt) (sat : Bool) (arch : Nat) : Key := { instr := .tc, a, b, d := s32, k := 32, arch, sat }
    let m := List.replicate 32 0x80
    gives (tc i8 i8 true 100) [(m, m, 0x7fffffff, 0x7fffffff)] &&
    gives (tc i8 i8 false 110) [(m, m, 0x7fffffff, 0x8007ffff)] &&
    gives (tc u8 i8 true 100) [(List.replicate 32 0xff, m, 0x80000000, 0x80000000)] &&
    gives (tc u8 i8 false 100) [(List.replicate 32 0xff, m, 0x80000000, 0x7ff01000)] &&
    gives (tc i8 i8 false 100) [(List.replicate 32 0xff, m, 0, 0x1000)] &&
    gives (tc i8 i8 true 110)
      [(List.replicate 16 1 ++ List.replicate 16 0xff, List.replicate 32 1, 0x7fffffff, 0x7fffffff)] = true := by
  decide +kernel

/-- T1622, m8n8k4 at `.f64`: the chain of `fma.rn.f64` from C through K in order (`fmaChain`). (1 + 2^-30) · (1 − 2^-30) − 1 rounds once (−2^-60; rounded products give 0); 1 + 1 − 1 + 2^-53 + 2^-53 ties to even at each step (1.0; an exact sum gives 1 + 2^-52), and so does 1 + 2^-53 + 2^-53 (1.0; the reversed chain gives 1 + 2^-52); 2^-70 + 2^100 + 2^-60 − 2^100 loses what the first two steps absorbed (+0); −0 plus four −0 products stays −0, as IEEE's sum of zeros does (`dot` gives +0). A nonfinite operand or C makes D any value (D37). -/
theorem t1622_f64 :
    let x := key (.sync 8) Float.f64 Float.f64 4
    let one := 0x3ff0000000000000
    let u := 0x3ca0000000000000
    gives x [(slots 4 [(0, 0x3ff0000000400000)], slots 4 [(0, 0x3fefffffff800000)], 0xbff0000000000000, 0xbc30000000000000),
      ([one, 0xbff0000000000000, u, u], List.replicate 4 one, one, one), ([one, u, u, 0], [one, one, one, 0], 0, one),
      ([0x4630000000000000, one, 0xc630000000000000, 0], [one, 0x3c30000000000000, one, 0], 0x3b90000000000000, 0),
      (List.replicate 4 0x8000000000000000, List.replicate 4 0, 0x8000000000000000, 0x8000000000000000)] &&
    anyValue x [(slots 4 [(0, 0x7ff0000000000000)], slots 4 [(0, one)], 0), (slots 4 [(0, one)], slots 4 [(0, one)], 0x7ff8000000000000)] &&
    !gives x [([one, u, u, 0], [one, one, one, 0], 0, 0x3ff0000000000001)] = true := by
  decide +kernel

/-! ## Refusals by name -/

/-- The measured paths (`mma.sync` on the A100, the H200 and the B300, its m16n8k8 16-bit, FP8, `.f64` and integer ones on the B300; `tcgen05.mma` on the B300, `.tf32` included), PTX's integer rule for `.kind::i8` on `sm_110a`, and the open ones: `mma.sync` on another architecture (the A10's `sm_86`); `tcgen05.mma` off the B300; mixed A and B other than FP8; an `.f16` D on `tcgen05.mma`; m16n8k8 with `.f16` operands off the B300; FP8 on `mma.sync` off the B300; `.f64` off the B300; integers on `tcgen05.mma` on the B300 (`.kind::i8`, which ptxas builds for none) or into `.f32`; and no path for a floating-point `tcgen05.mma` that saturates, which PTX fixes at "0 (NA)" (S:40062–40067); `mma.sync` of another M (`Instr.sync`: m16n8k4 at `.f64`, M = 8 at `.f16` or with a 256-bit integer row). -/
theorem paths_decided :
    [key (.sync 16) Float.f16 Float.f32 16 90, key (.sync 16) Float.bf16 Float.f32 16, key (.sync 16) Float.tf32 Float.f32 8, key (.sync 16) Float.f16 Float.f16 16 90,
      key (.sync 16) Float.f16 Float.f16 16 80, key (.sync 16) Float.f16 Float.f32 16 80, key (.sync 16) Float.bf16 Float.f32 16 80, key (.sync 16) Float.tf32 Float.f32 8 80,
      key (.sync 16) Float.f16 Float.f32 8, key (.sync 16) Float.bf16 Float.f32 8, key (.sync 16) Float.f16 Float.f16 8, key (.sync 16) Float.e4m3 Float.f32 32,
      Key.sync Float.e4m3 Float.e5m2 Float.f32 16 32 false 103, key (.sync 16) Float.e5m2 Float.f16 32, Key.sync i8 u8 s32 16 32 true 103,
      Key.sync u4 u4 s32 16 64 false 80, Key.sync i8 i8 s32 16 16 true 90, Key.sync i8 i8 s32 8 16 true 103,
      Key.sync u4 u4 s32 8 32 false 90, key (.sync 8) Float.f64 Float.f64 4, key .tc Float.f16 Float.f32 16, key .tc Float.bf16 Float.f32 16,
      key .tc Float.tf32 Float.f32 8, key .tc Float.e4m3 Float.f32 32, key .tc Float.e5m2 Float.f32 32,
      { key .tc Float.f16 Float.f32 32 110 with a := u8, b := i8, d := s32, sat := true }].all (·.check.toBool) &&
    [key (.sync 16) Float.f16 Float.f32 16 86, key .tc Float.f16 Float.f32 16 100, Key.sync Float.f16 Float.bf16 Float.f32 16 16 false 103,
      key .tc Float.f16 Float.f16 16, key (.sync 16) Float.f16 Float.f32 8 90,
      key (.sync 16) Float.e4m3 Float.f32 32 90, Key.sync Float.e4m3 Float.e5m2 Float.f16 16 32 false 90, key (.sync 8) Float.f64 Float.f64 4 90,
      { key .tc Float.f16 Float.f32 32 with a := i8, b := i8, d := s32 }, { key .tc Float.f16 Float.f32 32 100 with a := i8, b := i8 },
      { key .tc Float.f16 Float.f32 16 with sat := true }, Key.sync i8 i8 Float.f32 16 32 false 103,
      Key.sync i8 i8 s32 16 32 false 86, key (.sync 16) Float.f64 Float.f64 4, key (.sync 8) Float.f16 Float.f32 16,
      Key.sync i8 i8 s32 8 32 false 103, Key.sync u4 u4 s32 8 64 false 103].all (!·.check.toBool) = true := by
  decide +kernel

/-- The measured block-scaled paths (E2M1 with UE8M0 scales per 16 or 32 at K = 64 included, T1621, and per 32 at K = 32, T1760), and the open ones: E5M2 under `.kind::mxf8f6f4`, by E2M1 too; E2M1 with a UE4M3 scale per 32 (`sm_107f`'s, S:43405–43406), or per 16 at K = 32; `.kind::mxf8f6f4` off the B300. -/
theorem scaled_paths_decided :
    [mx8, nv4, mxf4, nv4u, scaled Float.e2m1 32 .ue8m0 32, { mx8 with a := Float.e2m1 }].all (·.check.toBool) &&
    [scaled Float.e5m2 32 .ue8m0 32, { mx8 with a := Float.e2m1, b := Float.e5m2 }, scaled Float.e2m1 64 .ue4m3 32, scaled Float.e2m1 32 .ue8m0 16,
      scaled Float.e4m3 32 .ue8m0 32 100].all (!·.check.toBool) = true := by
  decide +kernel

/-- A nonfinite value entering an element makes it any value (D37), each beside its finite twin computed: an infinite `.f16` A element beside zero B (and the twin, 1 · 0), a NaN C beside a nonzero product (C = 1: 2), an infinite C beside one (likewise), an E4M3 NaN in A (0x38, 1.0: 1), a NaN or infinite `.f16` C beside zero products (1.0 kept), and an infinite B element. -/
theorem nonfinite_any :
    let one := slots 16 [(0, 0x3c00)]
    anyValue (key (.sync 16) Float.f16 Float.f32 16) [(slots 16 [(0, 0x7c00)], List.replicate 16 0, 0), (one, one, 0x7fc00000), (one, one, 0x7f800000),
      (one, slots 16 [(0, 0xfc00)], 0)] &&
    gives (key (.sync 16) Float.f16 Float.f32 16) [(one, List.replicate 16 0, 0, 0), (one, one, 0x3f800000, 0x40000000)] &&
    anyValue (key .tc Float.e4m3 Float.f32 32) [(slots 32 [(5, 0x7f)], slots 32 [(5, 0x38)], 0)] &&
    gives (key .tc Float.e4m3 Float.f32 32) [(slots 32 [(5, 0x38)], slots 32 [(5, 0x38)], 0, 0x3f800000)] &&
    anyValue (key (.sync 16) Float.f16 Float.f16 16) [(List.replicate 16 0, List.replicate 16 0, 0x7c00), (List.replicate 16 0, List.replicate 16 0, 0x7e00)] &&
    gives (key (.sync 16) Float.f16 Float.f16 16) [(List.replicate 16 0, List.replicate 16 0, 0x3c00, 0x3c00)] = true := by
  decide +kernel

/-- NUMANY1 (`Numerics.lean:199–205`, D37): a nonfinite `B` element beside an all-zero `A` row still makes `D` any value (`0 * ∞` is not short-circuited to `0`), while all-zero `A` and `B` compute `C` (`S:34253–34277`, `S:43942–44200`). -/
theorem zero_times_nonfinite_any :
    anyValue (key (.sync 16) Float.f16 Float.f32 16)
      [(List.replicate 16 0, slots 16 [(0, 0x7c00)], 0x3f800000),
       (List.replicate 16 0, slots 16 [(0, 0x7e00)], 0)] &&
    gives (key (.sync 16) Float.f16 Float.f32 16) [(List.replicate 16 0, List.replicate 16 0, 0x3f800000, 0x3f800000)] &&
    anyValue (key .tc Float.f16 Float.f32 16) [(List.replicate 16 0, slots 16 [(0, 0x7c00)], 0x3f800000)] &&
    gives (key .tc Float.f16 Float.f32 16) [(List.replicate 16 0, List.replicate 16 0, 0x3f800000, 0x3f800000)] = true := by
  decide +kernel

#print axioms Lachesis.Numerics.Test.short_operand_vector_rejected
#print axioms Lachesis.Numerics.Test.t017
#print axioms Lachesis.Numerics.Test.t017_v4
#print axioms Lachesis.Numerics.Test.t020_bf16
#print axioms Lachesis.Numerics.Test.t020_tf32
#print axioms Lachesis.Numerics.Test.t212
#print axioms Lachesis.Numerics.Test.t263
#print axioms Lachesis.Numerics.Test.t298
#print axioms Lachesis.Numerics.Test.t945
#print axioms Lachesis.Numerics.Test.edges_f16
#print axioms Lachesis.Numerics.Test.edges_f32
#print axioms Lachesis.Numerics.Test.t058_zero_sign
#print axioms Lachesis.Numerics.Test.l1091_placement
#print axioms Lachesis.Numerics.Test.a100_window
#print axioms Lachesis.Numerics.Test.t945_a100
#print axioms Lachesis.Numerics.Test.t017_a100
#print axioms Lachesis.Numerics.Test.t493_r30
#print axioms Lachesis.Numerics.Test.f16_half_overflow
#print axioms Lachesis.Numerics.Test.t324
#print axioms Lachesis.Numerics.Test.t1576
#print axioms Lachesis.Numerics.Test.t1574
#print axioms Lachesis.Numerics.Test.t1574_wrong
#print axioms Lachesis.Numerics.Test.t1574_nan_scale
#print axioms Lachesis.Numerics.Test.anchors
#print axioms Lachesis.Numerics.Test.t1621
#print axioms Lachesis.Numerics.Test.t1620
#print axioms Lachesis.Numerics.Test.t1622_k8
#print axioms Lachesis.Numerics.Test.t1622_fp8
#print axioms Lachesis.Numerics.Test.t1622_int
#print axioms Lachesis.Numerics.Test.t1622_f64
#print axioms Lachesis.Numerics.Test.paths_decided
#print axioms Lachesis.Numerics.Test.scaled_paths_decided
#print axioms Lachesis.Numerics.Test.nonfinite_any
#print axioms Lachesis.Numerics.Test.zero_times_nonfinite_any

end Lachesis.Numerics.Test
