import Tests.Tmem
import Tests.FrontForms

/-! # Layout E and its boundary (hardware/b300-2026-12-26/weight-stationary) -/

namespace Lachesis.Tmem.Ws
open PTX.FormProbes

def line (form operands : String) : String :=
  kern ("  mov.u64 %rd4, 0;\n  tcgen05.mma." ++ form ++ " [%r1], " ++ operands ++ ";\n")

def form := "ws.cta_group::1.kind::f16"
def args := "%rd1, %rd2, %r2, %p0"

-- Literal zero after the predicate and omission give the same instruction. Both sources survive decoding.
#guard kcode (line form args) == kcode (line form (args ++ ", 0"))
#guard (kins (line form args)).any fun | .mma .wsF16 _ _ _ none _ _ [] none _ => true | _ => false
#guard (kins (line form "[%r3], %rd2, %r2, !%p0, 0")).any fun
  | .mma .wsF16 _ _ _ (some 0) _ _ [] none _ => true | _ => false

-- This includes a register just assigned zero, a disabled but nonzero descriptor and the working striped mask.
#guard [", %rd4", ", 1", ", 0x8100000000", ", -1", ", 0x10000000000000000"].all fun m =>
  verdict (line form (args ++ m)) == "refused"
#guard verdict (line form "%rd1, %rd2, %r2, {%r3,%r4,%r5,%r6}, %p0") == "refused"
#guard ["ws.cta_group::2.kind::f16", "ws.cta_group::1.kind::tf32", "ws.cta_group::1.kind::f8f6f4",
    "ws.cta_group::1.kind::i8", "ws.cta_group::1.kind::ti16", form ++ ".sp", form ++ ".collector::a::discard",
    form ++ ".collector::b0::discard", form ++ ".collector::b1::use"].all fun op =>
  verdict (line op args) == "refused"
#guard verdict (line "cta_group::1.kind::f16" (args ++ ", 0")) != "read"

/-- Dense M64 BF16, f32 output. -/
def idesc (n : Nat) : Nat := 0x04000490 + n / 8 * 2 ^ 17

def product (tm acc : Bool) (i d : Nat) (a : Nat := 0) (ms : List Nat := []) : Instr (Fin 3) :=
  .mma .wsF16 (.imm d) 0 (.imm (if tm then a else descA)) (if tm then some 0 else none)
    (.imm descB) (.imm i) (ms.map .imm) none (.imm acc.toNat)

def rejected (i : Instr (Fin 3)) : Bool := (Instr.step (envM i) {} .all .all i).isNone

/-- Other M or N, negation, shifts, saturation, transposed A, sparse, f16, lane masks, nonzero lanes,
and crossing either right edge give no step. The last legal D column is exercised below. -/
theorem outside : (let w := idesc 128
    ([idesc 64, idesc 192, w - 2 ^ 25, w + 2 ^ 26, w - 16, w - 128, w - 1024, w - 128 - 1024] ++
      [2, 3, 6, 13, 14, 15, 29, 30, 31].map (w + 2 ^ ·)).all (fun j => rejected (product false false j 0)) &&
    rejected (product false false w (16 * 2 ^ 16)) &&
    rejected (product true false w 0 (16 * 2 ^ 16)) && rejected (product true false w 0 505) &&
    rejected (product false false w 449) && rejected (product false false (idesc 256) 385) &&
    rejected (product true false w 0 0 [0,0,0,0])) = true := by native_decide

/-- Drive a complete step. A[0] = 1, A[64] = 2 (only present in Tensor Memory). B has 1, 2, 4 at
0, N/2-1, N/2. Old D holds 1 at column 0 and 2 at N/2. Check the two halves against independent
values, every output address, A's last location and the input-D footprint. -/
def matchesE (tm acc : Bool) (n : Nat) : Bool := Id.run do
  let h := n / 2
  let d := if tm then 0 else 512 - h
  let i := product tm acc (idesc n) d 504
  let a := 0x3f80 + if tm then 0x4000 * 2 ^ (256 * 64) else 0
  let b := 0x3f80 + 0x4000 * 2 ^ (256 * (h - 1)) + 0x4080 * 2 ^ (256 * h)
  let c := 0x3f800000 + 0x40000000 * 2 ^ (32 * h)
  let some (r, _) := Instr.step (envM i) {} (met (fun _ => none) [.num a, .num b, .num c]) .all i | return false
  let ⟨af, .read .weak (.feed op) _⟩ :: ⟨bf, .read .weak (.feed .src) _⟩ :: rest := r.unit.flatten | return false
  let some ⟨df, .write .weak v⟩ := rest.getLast? | return false
  let old := match rest with
    | [⟨cf, .read .weak (.feed .acc) _⟩, _] => acc && cf == df
    | [_] => !acc
    | _ => false
  let footprint := (List.range 64).flatMap fun row =>
    [row, row+64].flatMap fun lane => (List.range h).map fun j => cellAt (lane * 2 ^ 16 + d + j)
  return r.own == [[.issue (.mma d (64,n) true)]] && old && df == footprint && bf.length == n * 32 &&
    (if tm then op == .tmem && af.length == 1024 && af.getLast? == some (cellAt (127 * 2 ^ 16 + 511))
     else op == .src && af.length == 2048 && af.getLast? == some 2047) &&
    bits v 0 32 == (if acc then 0x40000000 else 0x3f800000) && bits v (32 * (h-1)) 32 == 0x40000000 &&
    bits v (32 * h) 32 == (if tm then (if acc then 0x41200000 else 0x41000000)
      else (if acc then 0x40c00000 else 0x40800000)) && bits v (32 * n) 32 == 0

theorem layout : ([128, 256].all fun n => [true, false].all fun tm =>
    [true, false].all fun acc => matchesE tm acc n) = true := by native_decide

/-- Equal address and dimensions give no cross-layout accumulator order. The A pairs are independent. -/
theorem pairs : (let e := AsyncOp.mma 0 (64,128) true
    let f := AsyncOp.mma 0 (64,128)
    piped e e dWr cRd && piped e e cRd dWr && piped e e dWr dWr && !piped e f dWr cRd &&
    !piped f e cRd dWr && !piped e f dWr dWr && piped e f aRd dWr && !piped e f shRd dWr &&
    piped (.tcCp true) e ⟨[0], .copy 0⟩ aRd && piped e (.tcCp true) aRd ⟨[0], .copy 0⟩ &&
    !piped e e dWr aRd) = true := by decide

end Lachesis.Tmem.Ws
