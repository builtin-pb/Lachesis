import Kernels.MegaMoe.Contract
import Lean

/-! # The decoded text, line by line

The decoder's result quoted as balanced trees, so that a literal line reduces in a few comparisons, and can be run. The quotation is untrusted: `quoted` checks it against the decoded text (`Text.lean`), line by line.
-/

namespace Lachesis.MegaMoe
open Front

abbrev Line := Guard Nat × Instr Nat

/-- The conversions of the text: to bf16, from it, and to FP8. -/
def toBf : AluOp := .fcvt (.flt Float.f32) Float.bf16 2 1 .rn false false false
def ofBf : AluOp := .fcvt (.flt Float.bf16) Float.f32 1 1 .rn false false false
def toFp8 : AluOp := .fcvt (.flt Float.f32) Float.e4m3 2 1 .rn false false true
/-- Its arithmetic on one number or two of single precision. -/
def fl (a : Float.Arith) (l : Nat) : AluOp := .flt a Float.f32 l .rn false false

open Lean Elab Term in
private def quoteBody (lo hi : Nat) : TermElabM Expr := do
  let .ok d := decodeKernelText text | throwError "decode failed"
  let lines := d.body.toArray
  let op (o : AluOp) (x : Nat) (as : List (Src Nat)) : Option String :=
    let as := (repr as).pretty 1000000
    if o = toBf then some s!"Lachesis.Instr.alu Lachesis.MegaMoe.toBf {x} {as}" else if o = ofBf then some s!"Lachesis.Instr.alu Lachesis.MegaMoe.ofBf {x} {as}" else if o = toFp8 then some s!"Lachesis.Instr.alu Lachesis.MegaMoe.toFp8 {x} {as}"
    else match o with
      | .flt a _ l _ _ _ => if o = fl a l then some s!"Lachesis.Instr.alu (Lachesis.MegaMoe.fl ({repr a}) {l}) {x} {as}" else none
      | _ => none
  let rec tree (fuel lo hi : Nat) : String :=
    match fuel with
    | 0 => "(none, Lachesis.Instr.exit)"
    | n+1 =>
      if hi ≤ lo+1 then
        match lines[lo]? with
        | some (g, .alu o x as) => match op o x as with
          | some s => s!"({(repr g).pretty 1000000}, {s})"
          | none => (repr (g, Instr.alu o x as)).pretty 1000000
        | some l => (repr l).pretty 1000000
        | none => "(none, Lachesis.Instr.exit)"
      else
        let m := (lo + hi) / 2
        s!"(bif Nat.blt i {m} then {tree n lo m} else {tree n m hi})"
  let .ok stx := Parser.runParserCategory (← getEnv) `term ("fun i : Nat => " ++ tree 20 lo hi) | throwError "cannot quote"
  elabTerm stx (some (← elabType (← `(Nat → Line))))

open Lean Elab Term in
elab "bodyLines%" lo:num hi:num : term => quoteBody lo.getNat hi.getNat

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
def line0 : Nat → Line := bodyLines% 0 512
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
def line1 : Nat → Line := bodyLines% 512 1024
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
def line2 : Nat → Line := bodyLines% 1024 1536
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
def line3 : Nat → Line := bodyLines% 1536 2048
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
def line4 : Nat → Line := bodyLines% 2048 2560
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
def line5 : Nat → Line := bodyLines% 2560 3072
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
def line6 : Nat → Line := bodyLines% 3072 3584
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
def line7 : Nat → Line := bodyLines% 3584 4096
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
def line8 : Nat → Line := bodyLines% 4096 4608
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
def line9 : Nat → Line := bodyLines% 4608 5120
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
def line10 : Nat → Line := bodyLines% 5120 5632
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
def line11 : Nat → Line := bodyLines% 5632 5930

/-- Line `i` of the kernel. -/
def line (i : Nat) : Line := (bif Nat.blt i 3072 then (bif Nat.blt i 1536 then (bif Nat.blt i 512 then line0 i else (bif Nat.blt i 1024 then line1 i else line2 i)) else (bif Nat.blt i 2048 then line3 i else (bif Nat.blt i 2560 then line4 i else line5 i))) else (bif Nat.blt i 4608 then (bif Nat.blt i 3584 then line6 i else (bif Nat.blt i 4096 then line7 i else line8 i)) else (bif Nat.blt i 5120 then line9 i else (bif Nat.blt i 5632 then line10 i else line11 i))))
/-- How many lines it has. -/
abbrev len : Nat := 5930

/-- The shared array, which the launch gives its size. -/
def smem : String := "_ZN9deep_gemm11smem_bufferE"
/-- A parameter's name, and its size and alignment. -/
def parName (i : Nat) : String := "_ZN9deep_gemm37sm100_fp8_fp4_mega_moe_inference_implILj17280ELj2048ELj2048ELj16ELj0ELj1ELj240ELj128ELj128ELj40ELj256ELj128ELj21120ELj168960ELj5ELj2048ELj2ELj128ELj128ELj256ELj148ELj1ELf7f800000ELb0ELf3f800000ELf00000000ELb0ELb1ELb0EN7cutlass12float_e4m3_tE13__nv_bfloat16Lb0ELj4096ELj2048ELj2048ELj2048ELj0ELj4ELj4ELj8ELj2ELj512ELj32ELj16ELj88ELj138240ENS_8mega_moe9inference8TaskInfoILb0EEEEEvPvPijNS_6layout9SymBufferIXT20_EEE14CUtensorMap_stSD_SD_SD_SD_SD_SD_SD_SD_SD_SD_SD_SD_SD_SD_SD_SD_SD_NSA_9inference21MegaMoEPartialActMapsEPKhPKT29_f_param_" ++ toString i
def parSize : List (Nat × Nat) := [(8, 8), (8, 8), (4, 4), (592, 8), (128, 128), (128, 128), (128, 128), (128, 128), (128, 128), (128, 128), (128, 128), (128, 128), (128, 128), (128, 128), (128, 128), (128, 128), (128, 128), (128, 128), (128, 128), (128, 128), (128, 128), (128, 128), (7168, 128), (8, 8), (8, 8), (4, 4)]
def pars : List Var := parSize.zipIdx.map fun ((n, a), i) => ⟨parName i, .param, 2 ^ 18 * (i + 1), n, a, []⟩
def smemVar : Var := ⟨smem, .shared, 1024, 0, 1024, []⟩

structure Decoded (d : KDecoded) : Prop where
  body : d.body = (List.range len).map line
  sregs : d.sregs = [.clusterCtarank, .tid .x, .laneid, .ctaid .x]
  peers : d.peers = true
  paired : d.paired = true
  ext : d.ext = some smem
  vars : d.V.vars = pars ++ [smemVar]
  params : d.V.vars.filter (·.space == .param) = pars
  nonshared : d.V.vars.filter (·.space != .shared) = pars
  shared (n : Nat) (hn : n = 205940) : (d.vars n).vars.filter (·.space == .shared) = [{ smemVar with size := 205940 }]
  names : (d.V.vars.map (·.name)).Nodup
  unfused : d.warned.unfused = 0 ∧ d.warned.guardedUni = 0

theorem quoted_all : ((List.range len).all fun i => decide (text.line i = line i)) = true := by decide +kernel
theorem quoted : (List.range len).map text.line = (List.range len).map line :=
  List.map_congr_left fun i hi => of_decide_eq_true (List.all_eq_true.1 quoted_all i hi)

set_option maxRecDepth 100000 in
theorem Decoded.of {d : KDecoded} (hd : decodeKernelText text = .ok d) : Decoded d :=
  Except.ok.inj (text.decoded.symm.trans hd) ▸
    { body := text.body.trans quoted, sregs := rfl, peers := rfl, paired := rfl, ext := rfl, vars := by decide +kernel, params := by decide +kernel, nonshared := by decide +kernel, shared := fun _ h => by subst h; decide +kernel
      names := by decide +kernel, unfused := by decide +kernel }

example : line 141 = line 141 := rfl

#print axioms Decoded.of
end Lachesis.MegaMoe
