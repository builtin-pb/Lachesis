import Kernels.MegaMoeEightGpus.Contract
import Lean

/-! # The decoded texts, line by line

The decoder's results quoted as balanced trees, so that a literal line reduces in a few comparisons. The quotation is untrusted: `decoded` checks it against the decoder's results, once for both texts.
-/

namespace Lachesis.MegaMoeEightGpus
open Front

abbrev Line := Guard Nat × Instr Nat
/-- A place as a thread of a program of several launches names it: its launch's own. -/
abbrev Loc := Option Nat × Front.Loc

/-- The conversions of the text: to bf16, two numbers at once or one, from it, and to FP8. -/
def toBf : AluOp := .fcvt (.flt Float.f32) Float.bf16 2 1 .rn false false false
def toBf1 : AluOp := .fcvt (.flt Float.f32) Float.bf16 1 1 .rn false false false
def ofBf : AluOp := .fcvt (.flt Float.bf16) Float.f32 1 1 .rn false false false
def toFp8 : AluOp := .fcvt (.flt Float.f32) Float.e4m3 2 1 .rn false false true
/-- Its arithmetic on one number or two of single precision, and of bf16. -/
def fl (a : Float.Arith) (l : Nat) : AluOp := .flt a Float.f32 l .rn false false
def flb (a : Float.Arith) (l : Nat) : AluOp := .flt a Float.bf16 l .rn false false

/-- What the front end puts behind the text of a launch that comes after others (`startAfter`): the wait for them, and the way to the first line. -/
def behind : List Line := [(none, .asyncWait .start), (none, .bra 0)]

open Lean Elab Term in
private def quoteBody (t : String) (more : List Line) (lo hi : Nat) : TermElabM Expr := do
  let .ok d := decodeKernelText t (dependent := true) | throwError "decode failed"
  let lines := (d.body ++ more).toArray
  let op (o : AluOp) : Option String :=
    if o = toBf then some "Lachesis.MegaMoeEightGpus.toBf" else if o = toBf1 then some "Lachesis.MegaMoeEightGpus.toBf1" else if o = ofBf then some "Lachesis.MegaMoeEightGpus.ofBf" else if o = toFp8 then some "Lachesis.MegaMoeEightGpus.toFp8"
    else match o with
      | .flt a _ l _ _ _ => if o = fl a l then some s!"(Lachesis.MegaMoeEightGpus.fl ({repr a}) {l})" else if o = flb a l then some s!"(Lachesis.MegaMoeEightGpus.flb ({repr a}) {l})" else none
      | _ => none
  let rec tree (fuel lo hi : Nat) : String :=
    match fuel with
    | 0 => "(none, Lachesis.Instr.exit)"
    | n+1 =>
      if hi ≤ lo+1 then
        match lines[lo]? with
        | some (g, .alu o x as) => match op o with
          | some s => s!"({(repr g).pretty 1000000}, Lachesis.Instr.alu {s} {x} {(repr as).pretty 1000000})"
          | none => (repr (g, Instr.alu o x as)).pretty 1000000
        | some l => (repr l).pretty 1000000
        | none => "(none, Lachesis.Instr.exit)"
      else
        let m := (lo + hi) / 2
        s!"(bif Nat.blt i {m} then {tree n lo m} else {tree n m hi})"
  let .ok stx := Parser.runParserCategory (← getEnv) `term ("fun i : Nat => " ++ tree 20 lo hi) | throwError "cannot quote"
  elabTerm stx (some (← elabType (← `(Nat → Line))))

open Lean Elab Term in
elab "bodyLines%" lo:num hi:num : term => quoteBody text behind lo.getNat hi.getNat
open Lean Elab Term in
elab "writerLines%" : term => quoteBody writerText [] 0 16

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
def line11 : Nat → Line := bodyLines% 5632 6144
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
def line12 : Nat → Line := bodyLines% 6144 6505

/-- Line `i` of the kernel; behind its 6503 lines the two of a launch that comes after others. -/
def line (i : Nat) : Line := (bif Nat.blt i 3072 then (bif Nat.blt i 1536 then (bif Nat.blt i 512 then line0 i else (bif Nat.blt i 1024 then line1 i else line2 i)) else (bif Nat.blt i 2048 then line3 i else (bif Nat.blt i 2560 then line4 i else line5 i))) else (bif Nat.blt i 4608 then (bif Nat.blt i 3584 then line6 i else (bif Nat.blt i 4096 then line7 i else line8 i)) else (bif Nat.blt i 5632 then (bif Nat.blt i 5120 then line9 i else line10 i) else (bif Nat.blt i 6144 then line11 i else line12 i))))
/-- How many lines the text has. -/
abbrev tlen : Nat := 6503
/-- How many there are with the two behind it. -/
abbrev len : Nat := 6505

/-- Line `i` of the writer. -/
def wline : Nat → Line := writerLines%

/-- **A thread's code is the text's**: the text, from its first line; or, in a launch that comes after others, with the two lines behind it, from the first of these. -/
def Text (e : Env Nat Loc) : Prop := (e.code = (List.range 6503).map line ∧ e.entry = 0) ∨ (e.code = (List.range 6505).map line ∧ e.entry = 6503)

/-- The shared array, which the launch gives its size. -/
def smem : String := "_ZN9deep_gemm11smem_bufferE"
/-- A parameter's name, and its size and alignment. -/
def parName (i : Nat) : String := "_ZN9deep_gemm37sm100_fp8_fp4_mega_moe_inference_implILj17280ELj7168ELj3072ELj384ELj1ELj6ELj192ELj128ELj128ELj32ELj256ELj128ELj122880ELj983040ELj6ELj7168ELj1ELj128ELj128ELj256ELj148ELj8ELf41200000ELb0ELf3f800000ELf00000000ELb0ELb1ELb0EN7cutlass6detail23float_e2m1_unpacksmem_tE13__nv_bfloat16Lb1ELj6144ELj7168ELj7168ELj3072ELj3072ELj4ELj4ELj8ELj2ELj512ELj5ELj48ELj640ELj138240ENS_8mega_moe9inference8TaskInfoILb1EEEEEvPvPijNS_6layout9SymBufferIXT20_EEE14CUtensorMap_stSE_SE_SE_SE_SE_SE_SE_SE_SE_SE_SE_SE_SE_SE_SE_SE_SE_NSB_9inference21MegaMoEPartialActMapsEPKhPKT29_f_param_" ++ toString i
def parSize : List (Nat × Nat) := [(8, 8), (8, 8), (4, 4), (592, 8), (128, 128), (128, 128), (128, 128), (128, 128), (128, 128), (128, 128), (128, 128), (128, 128), (128, 128), (128, 128), (128, 128), (128, 128), (128, 128), (128, 128), (128, 128), (128, 128), (128, 128), (128, 128), (7168, 128), (8, 8), (8, 8), (4, 4)]
def pars : List Var := parSize.zipIdx.map fun ((n, a), i) => ⟨parName i, .param, 2 ^ 18 * (i + 1), n, a, []⟩
def smemVar : Var := ⟨smem, .shared, 1024, 0, 1024, []⟩
/-- The writer's parameters. -/
def wpars : List Var := [⟨"dst", .param, 2 ^ 18, 8, 8, []⟩, ⟨"src", .param, 2 ^ 19, 8, 8, []⟩, ⟨"words", .param, 3 * 2 ^ 18, 4, 4, []⟩]

/-- What the decoder reads in the kernel. -/
structure DecodedK (d : KDecoded) : Prop where
  body : d.body = (List.range 6503).map line
  sregs : d.sregs = [.clusterCtarank, .tid .x, .laneid, .ctaid .x]
  peers : d.peers = true
  paired : d.paired = true
  ext : d.ext = some smem
  vars : d.V.vars = pars ++ [smemVar]
  params : d.V.vars.filter (·.space == .param) = pars
  nonshared : d.V.vars.filter (·.space != .shared) = pars
  shared (n : Nat) (hn : n = 229764) : (d.vars n).vars.filter (·.space == .shared) = [{ smemVar with size := 229764 }]
  names : (d.V.vars.map (·.name)).Nodup
  unfused : d.warned.unfused = 0
  guardedUni : d.warned.guardedUni = 0

/-- What it reads in the writer. -/
structure DecodedW (w : KDecoded) : Prop where
  body : w.body = (List.range 16).map wline
  sregs : w.sregs = [.ctaid .x, .ntid .x, .tid .x]
  peers : w.peers = false
  paired : w.paired = false
  ext : w.ext = none
  vars : w.V.vars = wpars
  names : (w.V.vars.map (·.name)).Nodup
  unfused : w.warned.unfused = 0
  guardedUni : w.warned.guardedUni = 0

/-- The two texts decoded: the writer's and the kernel's. -/
structure Decoded (w d : KDecoded) : Prop where
  writer : DecodedW w
  kernel : DecodedK d

def readBoth : List KDecoded → Bool
  | [w, d] => decide (w.body = (List.range 16).map wline ∧ w.sregs = [.ctaid .x, .ntid .x, .tid .x] ∧ w.peers = false ∧ w.paired = false ∧ w.ext = none ∧ w.V.vars = wpars ∧ (w.V.vars.map (·.name)).Nodup ∧ w.warned.unfused = 0 ∧ w.warned.guardedUni = 0) &&
    decide (d.body = (List.range 6503).map line ∧ d.sregs = [.clusterCtarank, .tid .x, .laneid, .ctaid .x] ∧ d.peers = true ∧ d.paired = true ∧
    d.ext = some smem ∧ d.V.vars = pars ++ [smemVar] ∧ d.V.vars.filter (·.space == .param) = pars ∧ d.V.vars.filter (·.space != .shared) = pars ∧
    (d.vars 229764).vars.filter (·.space == .shared) = [{ smemVar with size := 229764 }] ∧ (d.V.vars.map (·.name)).Nodup ∧ d.warned.unfused = 0 ∧ d.warned.guardedUni = 0)
  | _ => false

theorem both_read : (Except.ok [writerText.program, text.program] : Except String (List KDecoded)).toOption.any readBoth = true := by decide +kernel

theorem decoded : (texts.mapM (decodeKernelText · (dependent := true))).toOption.any readBoth = true := by rw [texts_read]; exact both_read

theorem Decoded.all {ds : List KDecoded} (hd : texts.mapM (decodeKernelText · (dependent := true)) = .ok ds) : ∃ w d, ds = [w, d] ∧ Decoded w d := by
  have h := decoded
  rw [hd] at h
  match ds, h with
  | [w, d], h =>
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 (show readBoth [w, d] = true from h)
    obtain ⟨a, b, c, e, f, g, i, j, k⟩ := of_decide_eq_true h1
    obtain ⟨a', b', c', e', f', g', i', j', l', m', o', u'⟩ := of_decide_eq_true h2
    exact ⟨w, d, rfl, ⟨a, b, c, e, f, g, i, j, k⟩, ⟨a', b', c', e', f', g', i', j', fun _ hn => hn ▸ l', m', o', u'⟩⟩

theorem Decoded.of {w d : KDecoded} (hd : texts.mapM (decodeKernelText · (dependent := true)) = .ok [w, d]) : Decoded w d := by
  obtain ⟨_, _, h, h'⟩ := Decoded.all hd
  cases h; exact h'

/-- The two lines behind the text. -/
theorem line_wait : line 6503 = (none, .asyncWait .start) := rfl
theorem line_start : line 6504 = (none, .bra 0) := rfl

end Lachesis.MegaMoeEightGpus
