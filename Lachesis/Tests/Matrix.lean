import Tools.Runner
import Front.Litmus

/-!
# EVT: `ldmatrix`, `stmatrix`, and `mma.sync`, decided on steps and programs

Each rule of `ldmatrix`, `stmatrix`, and `mma.sync` (`Front/Memory.lean`, `Front/Async.lean`, `Model/Syntax.lean`, `Model/Step.lean`,
`Front/Decode.lean`, `Tools/Search.lean`, `Front/Kernel.lean`), decided on both sides — on one lane's step (`Instr.step`,
`decide`) against an instance and on whole programs through the front end and checker (`Runner.summary`,
`Runner.runOf`, `native_decide`) — separating each plausible wrong reading:

* **Qualifier checking and named refusals** (S:34729–34865, S:35081–35198): `.m8n8.x{1,2,4}{.trans}.shared{::cta}.b16`
  and `stmatrix`'s `.m16n8.x{1,2,4}.trans….b8` decode in canonical and `nvcc` qualifier orders; generic or `.shared::cluster` addressing is refused as
  "by generic address", every other shape (`ldmatrix` `.m16n16.trans.b8`, `.m8n16.b8x16.{b6x16_p32,b4x16_p64}`,
  `.m16n16.trans.b8x16.{b6x16_p32,b4x16_p64}`, `.m8n16.s8.s4`, and their ill-formed
  variants) as "of another shape", a destination named twice by name; a missing `.sync`, `.aligned` or `.b16`,
  the other shape's type, `.m16n8` without its `.trans`, or a register vector of the wrong size, is not read (`matrix_parse_and_refusals`).
* **The coordinate map, packing, and `%laneid` at a shared label** (`matrixCoord`, `cat 16`, `Step.bits`,
  S:34886–34956, S:35130–35195): `matrixCoord` is a bijection on `(Fin 4 × Fin 8 × Fin 8)` in both `.trans = false` and
  `.trans = true` (`coord_bijection`, covering `.x4` across all 32 lanes), and `.m16n8.trans.b8`'s one onto its 512 bytes
  (`coord_bijection_m16n8`); direct `Instr.step` checks cover `.x4`
  footprints and packing, `.trans` footprints on `ldmatrix` and `stmatrix`, `cat 16` truncation when `Loaded 2` reads an
  object state, faulting (`s.fault = true`) when a supplier lane is absent from the launch (`Env.matrixCells` `none`),
  and `.x2` second-matrix register order and alignment (`step_x4_trans_and_scrutiny`); whole-program checks cover
  non-transposed and `.trans` fragment placement with `%laneid` at a shared label (`ldmatrix_coord_and_laneid`,
  `stmatrix_coord_and_trans`) and `.x2` across non-contiguous shared arrays for both `ldmatrix.x2` and `stmatrix.x2`
  (`matrix_x2_noncontiguous_and_order`).
* **16-byte row alignment, `.shared::cta` bounds, absent/exited lanes, and leftover halves** (`Env.matrixOk`,
  `Env.matrixCells`, `ldMatrixChoices`, S:34862, S:34919–34924, S:35119–35120, S:35174–35175): any supplier lane
  `0 … 8·n - 1` offering a misaligned or out-of-bounds row address (on `.x1` or `.x2`), or an absent supplier lane in a
  partial warp launch, makes the program undefined; an unused lane `≥ 8·n` offering a misaligned address does not; an
  exited warp lane hangs the remaining lanes at `syncEvs` (D-EX); leftover shared memory admits a 32-bit written value
  with distinct 16-bit halves (`matrix_alignment_bounds_and_suppliers`).
* **`.sync.aligned` warp convergence** (`MeetOk`, D-WARP, `syncEvs`, D-EX, S:34854–34860, S:35111–35117):
  lanes diverging across two `ldmatrix` sites or across `ldmatrix` and `stmatrix` are undefined; a lane skipping the
  instruction under a split predicate guard hangs its mates at `syncEvs`; converged lanes and a uniformly false guard
  are clean (`matrix_aligned_convergence`).
* **Weak memory operations** (S:34854–34855, S:34959, S:35111–35112, S:35197): `.sync` waits for warp arrival without
  ordering memory across lanes, so another lane's unsynchronized `st.shared` before `ldmatrix` or `ld.shared` after
  `stmatrix` races and admits stale values, `bar.warp.sync` orders it cleanly and forbids stale values, and a lane's own
  `ld.shared` after its own `stmatrix` fragment write is ordered in program order (`matrix_weak_memory`).
* **`mma.sync.aligned` qualifier checking, launch `arch`, `D15`/`D37`, and warp rendezvous**
  (`mmaSyncOuts`, `LitmusFile.arch`, `KLaunch.arch`, S:33078–33460, S:34102–34310;
  D15, D37): the 4 measured paths decode across `arch ∈ {80, 90, 103}` while an unmeasured architecture (`arch 100`),
  `arch 75` and below, and unmeasured forms (`.m16n8k8` `.f16`/`.bf16`, `.f64` with or without `.rn`/`.rz`/`.rm`/`.rp`, FP8,
  `.kind::f8f6f4`, `.u8/.s8`, `.u4/.s4`, `.b1`, `.block_scale`, `mma.sp`, `wmma`, `wgmma`, `movmatrix`) are refused by
  name (`mma_parse_and_refusals`); `Instr.step` and fast whole-program checks cover the `D37` nonfinite/finite pair
  (`T493`, both `.f32` and packed `.f16x2`), `d1`/`d2` and `a0`/`a1` separation (`T017`, `T058`), `arch 80` vs `arch 103`
  `.f16` RNE join (`T298`, `T945`), `.bf16`/`.tf32` (`d = c`), `KLaunch.arch`, missing-lane fault (D-SH),
  and exited-lane hang (`D-EX`) (`mma_step_and_programs`).
-/

namespace Lachesis.Matrix

open Lachesis Runner

/-- A one-thread text for parser and decode checks. -/
def oneThread (body : String) : String :=
  "name matrix-parse\nexpect allowed\nblock 32\ndecl .global .u32 out0;\nlocal .shared .align 16 .b8 tile[128];\n" ++
  s!"thread 0 0\n  mov.u32 %r3, tile;\n  mov.u32 %r4, 0;\n  mov.u32 %r5, 0;\n  mov.u32 %r6, 0;\n  mov.u32 %r7, 0;\n{body}" ++
  "  st.global.u32 [out0], %r4;\nfinal out0 = 0\n"

/-- A single-warp litmus text (`block 32`) launching the listed `lanes` (head `0`) sharing label `W:` (`bra W;`). -/
def warpLanes (lanes : List Nat) (decls body tail : String) : String :=
  let h := lanes.headD 0
  let peers := String.join (lanes.drop 1 |>.map fun k => s!"thread 0 {k}\n  bra W;\n")
  s!"name matrix\nexpect allowed\nblock 32\ndecl .global .u32 out0;\n{decls}thread 0 {h}\n  W:\n{body}{peers}{tail}"

def decodes (text : String) : Bool := (Front.readLitmus text).isOk

def refusedWith (sub : String) (text : String) : Bool :=
  match Front.readLitmus text with
  | .error e => e.startsWith "refused:" && (e.splitOn sub).length > 1
  | .ok _ => false

/-- Not read, and not refused by name (`NOTCOV`). -/
def malformed (text : String) : Bool :=
  match testOf text with
  | .error e => !e.startsWith "refused"
  | .ok _ => false

/-- Faults and outcome admissibility across the full execution search without the 14-event stall search (`searchOf` with
`progress := fun _ => false`: used on 4-lane `.x2` programs whose 24+ events exceed `Check.stalls`'s 14-event cap). -/
def execSummary (text : String) : Option (List String × Bool) :=
  match testOf text with
  | .ok T =>
    let r := Id.run (searchOf T 400 64 (fun _ => false))
    let v := verdictOfFound r
    if r.gap.isNone && !r.opened then some (v.faults, v.admits) else none
  | .error _ => none

/-- Witness-search mark and faults (`runOf false`, stopping at the first admitted witness as `evtchk` does: used on
8-lane `.trans` `expect allowed` checks where exhaustive enumeration has `8! = 40,320` rendezvous coherence orders, and
on 32-lane full-warp `mma.sync` tests). -/
def witnessSummary (text : String) : Option (List String × Bool) :=
  match testOf text with
  | .ok T =>
    let r := Id.run (runOf false T 400 64)
    let v := verdictOfFound r
    if (markOf T r).1 == .pass then some (v.faults, v.admits) else none
  | .error _ => none

/-! ## 1. Qualifier checking and named refusals -/

/-- Supported `.m8n8.x{1,2,4}{.trans}.shared{::cta}.b16` forms decode (both PTX syntax order and `nvcc`'s `.x4.trans.m8n8`
order); every other shape and address is refused by name, a destination named twice too; a missing qualifier or a
register vector of the wrong size is not read, rather than collapsing into `.m8n8.x1.b16`. -/
theorem matrix_parse_and_refusals :
    decodes (oneThread "  ldmatrix.sync.aligned.m8n8.x1.shared.b16 {%r4}, [%r3];\n") = true ∧
    decodes (oneThread "  ldmatrix.sync.aligned.m8n8.x2.trans.shared::cta.b16 {%r4, %r5}, [%r3];\n") = true ∧
    decodes (oneThread "  ldmatrix.sync.aligned.m8n8.x4.shared.b16 {%r4, %r5, %r6, %r7}, [%r3];\n") = true ∧
    decodes (oneThread "  ldmatrix.sync.aligned.x4.trans.m8n8.shared.b16 {%r4, %r5, %r6, %r7}, [%r3];\n") = true ∧
    decodes (oneThread "  stmatrix.sync.aligned.m8n8.x1.shared.b16 [%r3], {%r4};\n") = true ∧
    decodes (oneThread "  stmatrix.sync.aligned.m8n8.x2.trans.shared::cta.b16 [%r3], {%r4, %r5};\n") = true ∧
    decodes (oneThread "  stmatrix.sync.aligned.m8n8.x4.shared.b16 [%r3], {%r4, %r5, %r6, %r7};\n") = true ∧
    refusedWith "by generic address"
      (oneThread "  ldmatrix.sync.aligned.m8n8.x1.b16 {%r4}, [%r3];\n") = true ∧
    refusedWith "by generic address"
      (oneThread "  stmatrix.sync.aligned.m8n8.x1.b16 [%r3], {%r4};\n") = true ∧
    refusedWith "of another shape"
      (oneThread "  ldmatrix.sync.aligned.m16n16.x1.trans.shared.b8 {%r4, %r5}, [%r3];\n") = true ∧
    refusedWith "of another shape"
      (oneThread "  ldmatrix.sync.aligned.m16n16.x2.trans.shared::cta.b8 {%r4, %r5, %r6, %r7}, [%r3];\n") = true ∧
    refusedWith "of another shape"
      (oneThread "  ldmatrix.sync.aligned.m8n16.x1.shared.b8x16.b6x16_p32 {%r4}, [%r3];\n") = true ∧
    refusedWith "of another shape"
      (oneThread "  ldmatrix.sync.aligned.m8n16.x2.shared::cta.b8x16.b4x16_p64 {%r4, %r5}, [%r3];\n") = true ∧
    refusedWith "of another shape"
      (oneThread "  ldmatrix.sync.aligned.m16n16.x1.trans.shared.b8x16.b6x16_p32 {%r4, %r5}, [%r3];\n") = true ∧
    refusedWith "of another shape"
      (oneThread "  ldmatrix.sync.aligned.m16n16.x2.trans.shared.b8x16.b4x16_p64 {%r4, %r5, %r6, %r7}, [%r3];\n") = true ∧
    refusedWith "of another shape"
      (oneThread "  ldmatrix.sync.aligned.m8n16.x4.shared.s8.s4 {%r4, %r5, %r6, %r7}, [%r3];\n") = true ∧
    decodes (oneThread "  stmatrix.sync.aligned.m16n8.x1.trans.shared.b8 [%r3], {%r4};\n") = true ∧
    decodes (oneThread "  stmatrix.sync.aligned.m16n8.x2.trans.shared::cta.b8 [%r3], {%r4, %r5};\n") = true ∧
    malformed (oneThread "  stmatrix.sync.aligned.m16n8.x1.trans.shared.b16 [%r3], {%r4};\n") = true ∧
    malformed (oneThread "  stmatrix.sync.aligned.m8n8.x1.trans.shared.b8 [%r3], {%r4};\n") = true ∧
    malformed (oneThread "  ldmatrix.sync.aligned.m8n8.x1.shared.b16 {%r4, %r5}, [%r3];\n") = true ∧
    malformed (oneThread "  stmatrix.sync.aligned.m8n8.x2.shared.b16 [%r3], {%r4};\n") = true ∧
    refusedWith "named twice"
      (oneThread "  ldmatrix.sync.aligned.m8n8.x2.shared.b16 {%r4, %r4}, [%r3];\n") = true ∧
    malformed (oneThread "  ldmatrix.aligned.m8n8.x1.shared.b16 {%r4}, [%r3];\n") = true ∧
    malformed (oneThread "  ldmatrix.sync.m8n8.x1.shared.b16 {%r4}, [%r3];\n") = true ∧
    malformed (oneThread "  ldmatrix.sync.aligned.m8n8.x1.shared.b8 {%r4}, [%r3];\n") = true ∧
    malformed (oneThread "  ldmatrix.sync.aligned.m8n8.x1.shared.u16 {%r4}, [%r3];\n") = true ∧
    refusedWith "of another shape"
      (oneThread "  ldmatrix.sync.aligned.m16n16.x1.shared.b8 {%r4, %r5}, [%r3];\n") = true ∧
    refusedWith "of another shape"
      (oneThread "  ldmatrix.sync.aligned.m16n16.x4.trans.shared.b8 {%r4, %r5, %r6, %r7}, [%r3];\n") = true ∧
    refusedWith "of another shape"
      (oneThread "  ldmatrix.sync.aligned.m8n16.x1.trans.shared.s8.s4 {%r4}, [%r3];\n") = true ∧
    malformed (oneThread "  stmatrix.sync.aligned.m16n8.x1.shared.b8 [%r3], {%r4};\n") = true ∧
    refusedWith "by generic address"
      (oneThread "  ldmatrix.sync.aligned.m8n8.x1.shared::cluster.b16 {%r4}, [%r3];\n") = true := by
  repeat (first | refine ⟨?_, ?_⟩ | native_decide)

/-! ## 2. Step-level `.x4` coordinate bijection, `.trans`, and scrutiny step checks -/

/-- Across all 32 warp lanes, 4 matrices (`.x4`), and 2 half-words (`32 × 4 × 2 = 256` fragment slots), `matrixCoord`
visits 256 distinct `(supplierLane, byteOffset)` pairs within `supplierLane < 32` and even `byteOffset < 16`, in both
non-transposed and `.trans` modes (Figures 107 and 110, S:34886–34956, S:35130–35195). -/
theorem coord_bijection :
    (let pts (tr : Bool) := (List.finRange 32).flatMap fun l =>
      (List.range 4).flatMap fun m => (List.range 2).map fun h => matrixCoord l 2 tr m h
     (pts false).eraseDups.length == 256 &&
     (pts true).eraseDups.length == 256 &&
     (pts false).all (fun (q, o) => q < 32 && o < 16 && o % 2 == 0) &&
     (pts true).all (fun (q, o) => q < 32 && o < 16 && o % 2 == 0)) = true := by native_decide

/-- The same of `.m16n8.trans.b8`: 512 bytes, each written once (Figure 111, S:35187–35195). -/
theorem coord_bijection_m16n8 :
    (let pts := (List.finRange 32).flatMap fun l =>
      (List.range 4).flatMap fun m => (List.range 4).map fun h => matrixCoord l 1 true m h
     pts.eraseDups.length == 512 && pts.all (fun (q, o) => q < 32 && o < 16)) = true := by native_decide

/-- Step environment with 512 bytes of `.shared::cta` memory `[0, 512)` for direct `Instr.step` checks. -/
def envM (t : Nat) (i : Instr (Fin 4)) : Env (Fin 4) Nat :=
  { code := [(none, i), (none, .exit)], tid := t, wgLanes := full, ctaSize := 32, cluSize := 32,
    locate := fun sp al a => if sp = .sp .shared ∧ a < 512 ∧ a % al = 0 then some a else none,
    bar := fun b => 100 + b.val, round := fun m => m, meet := fun k => 200 + k }

/-- A 32-lane instance where each lane `q` offers row address `16 · q`. -/
def rows32 : Offers := fun q => some ⟨0, 16 * q.val⟩

/-- A 2-lane partial instance (`lanes 0, 1` offering `0, 16`; `lanes 2 … 31` absent). -/
def inst2 : Offers
  | ⟨0, _⟩ => some { site := 0, arg := 0 }
  | ⟨1, _⟩ => some { site := 0, arg := 16 }
  | _ => none

def mtOf (i : Offers) : Meet := (i, .arrived 0, .arrived 32)

/-- Direct `Instr.step` checks:
1. `.x4` `ldmatrix` on lane 5 emits the 2 `syncEvs` rendezvous stages plus 8 weak 2-byte reads across supplier lanes
   `1, 9, 17, 25` (`r.own.length = 3`) and packs each `(lo, hi)` pair into `ds[0..3]`; arity 3 has no step;
2. `.x1.trans` on lane 5 (`g = 1, c = 2, 3`) reads/writes `[34, 35]` (low half, supplier lane 2) and `[50, 51]` (high
   half, supplier lane 3);
3. `cat 16` truncates `Loaded 2` values on object states (`.mbar (.fresh 1)`, `2 ^ 16 + 5` and `2 ^ 16 + 7`, where
   `lo + 2 ^ 16 * hi ≥ 2 ^ 32` overflowed 32 bits) to 32 bits (`0x00070005 < 2 ^ 32`);
4. When a supplier lane is absent (`inst2` on lane 1 `.trans`, `i 2 = i 3 = none`), `ldmatrix` and `stmatrix` emit only
   the 2 rendezvous stages (`r.own.length = 2`, zero memory accesses) with `s.fault = true` (`D-SH`);
5. `.x2` `stmatrix` on lane 0 writes `%r0` halves to `[0, 1]` and `[2, 3]` and `%r1` halves to `[256, 257]` and
   `[258, 259]`, faults when supplier lane 9 (`8 ≤ 9 < 16`) offers misaligned `258`, and ignores unused lane 16 (`16 ≥ 8·2`)
   offering `258`;
6. `.m16n8.trans.b8` `stmatrix` on lane 5 writes its elements 0 and 1 to byte 1 of rows 2 and 3, and 2 and 3 to byte 9. -/
theorem step_x4_trans_and_scrutiny :
    ((Instr.step (envM 5 (.ldmatrix false [0, 1, 2, 3] (.imm 80))) {}
      (.ldmatrix false [0, 1, 2, 3] (.imm 80))
      (mtOf rows32, [(.num 1, 1), (.num 2, 2), (.num 3, 3), (.num 4, 4),
                     (.num 5, 5), (.num 6, 6), (.num 7, 7), (.num 8, 8)])).map
      fun (r, s) => (r.own.length, s.fault, [0, 1, 2, 3].map s.regs)) =
      some (3, false, [some (1 + 65536 * 2), some (3 + 65536 * 4),
                       some (5 + 65536 * 6), some (7 + 65536 * 8)]) ∧
    (Instr.step (envM 0 (.stmatrix 2 false (.imm 0) [.imm 1, .imm 2, .imm 3])) {}
      (.stmatrix 2 false (.imm 0) [.imm 1, .imm 2, .imm 3]) (mtOf rows32)).isNone = true ∧
    ((Instr.step (envM 5 (.ldmatrix true [0] (.imm 80))) {}
      (.ldmatrix true [0] (.imm 80))
      (mtOf rows32, [(.num 0x0021, 0x0021), (.num 0x0031, 0x0031)])).map
      fun (r, s) => (r.own.getD 2 [], s.fault, s.regs 0)) =
      some ([.acc ⟨[34, 35], .read .weak .ret (.num 0x0021)⟩,
             .acc ⟨[50, 51], .read .weak .ret (.num 0x0031)⟩], false, some 0x00310021) ∧
    ((Instr.step (envM 5 (.stmatrix 2 true (.imm 80) [.imm 0x00bb00aa])) {}
      (.stmatrix 2 true (.imm 80) [.imm 0x00bb00aa]) (mtOf rows32)).map
      fun (r, s) => (r.own.getD 2 [], s.fault)) =
      some ([.acc ⟨[34, 35], .write .weak 0x00aa⟩, .acc ⟨[50, 51], .write .weak 0x00bb⟩], false) ∧
    ((Instr.step (envM 5 (.stmatrix 1 true (.imm 80) [.imm 0xddccbbaa])) {}
      (.stmatrix 1 true (.imm 80) [.imm 0xddccbbaa]) (mtOf rows32)).map
      fun (r, s) => (r.own.getD 2 [], s.fault)) =
      some ([.acc ⟨[33], .write .weak 0xaa⟩, .acc ⟨[49], .write .weak 0xbb⟩,
             .acc ⟨[41], .write .weak 0xcc⟩, .acc ⟨[57], .write .weak 0xdd⟩], false) ∧
    (let mbs := Val.mbar (MbState.fresh 1)
     ((Instr.step (envM 0 (.ldmatrix false [0] (.imm 0))) {}
      (.ldmatrix false [0] (.imm 0))
      (mtOf inst2, [(mbs, 2 ^ 16 + 5), (mbs, 2 ^ 16 + 7)])).map fun (_, s) => s.regs 0)) =
      some (some 0x00070005) ∧
    ((Instr.step (envM 1 (.ldmatrix true [0] (.imm 16))) {}
      (.ldmatrix true [0] (.imm 16))
      (mtOf inst2, [(.num 0xbeef, 0xbeef), (.num 0xdead, 0xdead)])).map
      fun (r, s) => (r.own.length, s.fault, s.regs 0)) =
      some (2, true, none) ∧
    ((Instr.step (envM 1 (.stmatrix 2 true (.imm 16) [.imm 0x00070005])) {}
      (.stmatrix 2 true (.imm 16) [.imm 0x00070005]) (mtOf inst2)).map
      fun (r, s) => (r.own.length, s.fault)) =
      some (2, true) ∧
    (let rows16 : Offers := fun q => if q.val < 8 then some ⟨0, 16 * q.val⟩ else some ⟨0, 256 + 16 * (q.val - 8)⟩
     ((Instr.step (envM 0 (.stmatrix 2 false (.imm 0) [.imm 0x000b000a, .imm 0x000d000c])) {}
      (.stmatrix 2 false (.imm 0) [.imm 0x000b000a, .imm 0x000d000c]) (mtOf rows16)).map
      fun (r, s) => (r.own.getD 2 [], s.fault))) =
      some ([.acc ⟨[0, 1], .write .weak 0x000a⟩, .acc ⟨[2, 3], .write .weak 0x000b⟩,
             .acc ⟨[256, 257], .write .weak 0x000c⟩, .acc ⟨[258, 259], .write .weak 0x000d⟩], false) ∧
    (let bad9 : Offers := fun q =>
       if q.val = 9 then some ⟨0, 258⟩
       else if q.val < 8 then some ⟨0, 16 * q.val⟩ else some ⟨0, 256 + 16 * (q.val - 8)⟩
     ((Instr.step (envM 0 (.stmatrix 2 false (.imm 0) [.imm 0, .imm 0])) {}
      (.stmatrix 2 false (.imm 0) [.imm 0, .imm 0]) (mtOf bad9)).map fun (_, s) => s.fault)) = some true ∧
    (let ok16 : Offers := fun q =>
       if q.val = 16 then some ⟨0, 258⟩
       else if q.val < 8 then some ⟨0, 16 * q.val⟩ else some ⟨0, 256 + 16 * (q.val - 8)⟩
     ((Instr.step (envM 0 (.stmatrix 2 false (.imm 0) [.imm 0, .imm 0])) {}
      (.stmatrix 2 false (.imm 0) [.imm 0, .imm 0]) (mtOf ok16)).map fun (_, s) => s.fault)) = some false := by
  repeat (first | refine ⟨?_, ?_⟩ | decide)

/-! ## 3. Whole-program `.m8n8.b16` coordinate map, `.x2` non-contiguous matrices, and `%laneid` at a shared label -/

/-- Closed 3-lane warp (`[0, 1, 5]`) sharing label `W:`; lane 5 (`g = 1, cols = 2, 3`) writes row 1 cols 2..3
(`[tile+20]`), row 2 col 1 (`[tile+34]`), row 3 col 1 (`[tile+50]`) and lane 5's own row (`[tile+84]`), and all launched
lanes compute `tile + 16 * %laneid` and execute `ldmatrix.sync.aligned.m8n8.x1.shared.b16`; lane 5 stores `%r4`. -/
def ldCoordProg (v : Nat) : String :=
  warpLanes [0, 1, 5] "local .shared .align 16 .b8 tile[128];\n"
    ("  mov.u32 %r30, %laneid;\n  setp.eq.u32 %p5, %r30, 5;\n" ++
     "  @%p5 st.shared.u32 [tile+20], 0x00130012;\n" ++
     "  @%p5 st.shared.u16 [tile+34], 0x0021;\n" ++
     "  @%p5 st.shared.u16 [tile+50], 0x0031;\n" ++
     "  @%p5 st.shared.u32 [tile+84], 0x00990088;\n" ++
     "  shl.b32 %r2, %r30, 4;\n  mov.u32 %r3, tile;\n  add.u32 %r3, %r3, %r2;\n" ++
     "  ldmatrix.sync.aligned.m8n8.x1.shared.b16 {%r4}, [%r3];\n" ++
     "  @%p5 st.global.u32 [out0], %r4;\n")
    s!"final out0 = {v}\n"

/-- 8-lane `[0..7]` `.trans` whole-program probe (`expect bad`, stopping at witness 1): lane 0 stores `[tile+34]`
without `bar.warp.sync` before `ldmatrix.sync.aligned.m8n8.x1.trans.shared.b16` (where lane 5's `.trans` low-half read of
row 2 col 1 `[tile+34]` conflicts unordered with lane 0's store, producing `"race"`, whereas non-transposed `[0, 1, 5]`
reads `[tile+0..7]` and `[tile+20..23]` with no race at `[tile+34]`). -/
def ldTransRaceProg (trans : Bool) : String :=
  let lanes := if trans then List.range 8 else [0, 1, 5]
  let peers := String.join (lanes.drop 1 |>.map fun k => s!"thread 0 {k}\n  bra W;\n")
  s!"name ld-trans-probe\nexpect bad\nblock 32\ndecl .global .u32 out0;\nlocal .shared .align 16 .b8 tile[128];\n" ++
  "thread 0 0\n  W:\n  mov.u32 %r30, %laneid;\n  setp.eq.u32 %p0, %r30, 0;\n" ++
  "  @%p0 st.shared.u16 [tile+34], 0x0021;\n" ++
  "  shl.b32 %r2, %r30, 4;\n  mov.u32 %r3, tile;\n  add.u32 %r3, %r3, %r2;\n" ++
  s!"  ldmatrix.sync.aligned.m8n8.x1{if trans then ".trans" else ""}.shared.b16 \{%r4}, [%r3];\n" ++
  peers ++ "final out0 = 0\n"

set_option maxHeartbeats 2000000 in
/-- Figure 107 (S:34926–34956) and `%laneid` at a shared label: without `.trans` (`[0, 1, 5]`, `3! = 6` coherence orders),
lane 5 reads row 1 cols 2..3 from supplier lane 1 (`0x00130012` at `[tile+20]`), separating swapped halves (`0x00120013`),
`.trans` (`0x00310021`) and reading its own lane's row 5 (`0x00990088` at `[tile+84]`), and has no race with lane 0's
store at `[tile+34]`; with `.trans` (`[0..7]`), lane 5's read of row 2 col 1 `[tile+34]` races with lane 0's store. -/
theorem ldmatrix_coord_and_laneid :
    execSummary (ldCoordProg 0x00130012) = some (["leftover"], true) ∧
    execSummary (ldCoordProg 0x00120013) = some (["leftover"], false) ∧
    execSummary (ldCoordProg 0x00310021) = some (["leftover"], false) ∧
    execSummary (ldCoordProg 0x00990088) = some (["leftover"], false) ∧
    (execSummary (ldTransRaceProg false)).map (·.1.contains "race") = some false ∧
    (witnessSummary (ldTransRaceProg true)).map (·.1.contains "race") = some true := by
  repeat (first | refine ⟨?_, ?_⟩ | native_decide)

/-- `.x2` over two non-contiguous shared arrays `tileA` and `tileB` separated by `gap` on the closed 4-lane subset
`[0, 2, 8, 10]` (`4! = 24` coherence orders): lanes `0, 2` offer `tileA + 16·lane` and lanes `8, 10` offer
`tileB + 16·(lane - 8)`. -/
def ldX2Prog (pickSecond : Bool) (v : Nat) : String :=
  warpLanes [0, 2, 8, 10]
    "local .shared .align 16 .b8 tileA[128];\nlocal .shared .align 16 .b8 gap[16];\nlocal .shared .align 16 .b8 tileB[128];\n"
    ("  mov.u32 %r30, %laneid;\n  setp.eq.u32 %p0, %r30, 0;\n" ++
     "  @%p0 st.shared.u32 [tileA+0], 0x000b000a;\n" ++
     "  @%p0 st.shared.u32 [gap+0], 0x00ff00ee;\n" ++
     "  @%p0 st.shared.u32 [tileB+0], 0x000d000c;\n" ++
     "  and.b32 %r1, %r30, 7;\n  shl.b32 %r2, %r1, 4;\n" ++
     "  mov.u32 %r20, tileA;\n  add.u32 %r20, %r20, %r2;\n" ++
     "  mov.u32 %r21, tileB;\n  add.u32 %r21, %r21, %r2;\n" ++
     "  setp.lt.u32 %p1, %r30, 8;\n  selp.u32 %r3, %r20, %r21, %p1;\n" ++
     "  ldmatrix.sync.aligned.m8n8.x2.shared.b16 {%r4, %r5}, [%r3];\n" ++
     s!"  @%p0 st.global.u32 [out0], {if pickSecond then "%r5" else "%r4"};\n")
    s!"final out0 = {v}\n"

/-- Whole-program `stmatrix.x2` on `[0, 2, 8, 10]`: lane 0 stores `%r4 = 0x000b000a` to matrix 0 (`tileA`) and
`%r5 = 0x000d000c` to matrix 1 (`tileB`), then reads back `target` (`"[tileA+0]"` or `"[tileB+0]"`). -/
def stX2Prog (target : String) (v : Nat) : String :=
  warpLanes [0, 2, 8, 10] "local .shared .align 16 .b8 tileA[128];\nlocal .shared .align 16 .b8 tileB[128];\n"
    ("  mov.u32 %r30, %laneid;\n  setp.eq.u32 %p0, %r30, 0;\n  setp.lt.u32 %p1, %r30, 8;\n" ++
     "  and.b32 %r1, %r30, 7;\n  shl.b32 %r2, %r1, 4;\n" ++
     "  mov.u32 %r20, tileA;\n  add.u32 %r20, %r20, %r2;\n" ++
     "  mov.u32 %r21, tileB;\n  add.u32 %r21, %r21, %r2;\n" ++
     "  selp.u32 %r3, %r20, %r21, %p1;\n" ++
     "  mov.u32 %r4, 0x000b000a;\n  mov.u32 %r5, 0x000d000c;\n" ++
     "  stmatrix.sync.aligned.m8n8.x2.shared.b16 [%r3], {%r4, %r5};\n" ++
     s!"  @!%p0 exit;\n  ld.shared.u32 %r8, {target};\n  st.global.u32 [out0], %r8;\n")
    s!"final out0 = {v}\n"

set_option maxHeartbeats 2000000 in
/-- `.x2` accesses matrix 0 at supplier lanes `0 … 7` (`tileA`, `0x000b000a`) and matrix 1 at supplier lanes `8 … 15`
(`tileB`, `0x000d000c`, not `tileA + 128` = `gap` = `0x00ff00ee`), separating swapped or single-matrix readings on both
`ldmatrix.x2` (S:34897–34901) and `stmatrix.x2` (S:35183–35185). -/
theorem matrix_x2_noncontiguous_and_order :
    execSummary (ldX2Prog false 0x000b000a) = some (["leftover"], true) ∧
    execSummary (ldX2Prog false 0x000d000c) = some (["leftover"], false) ∧
    execSummary (ldX2Prog true 0x000d000c) = some (["leftover"], true) ∧
    execSummary (ldX2Prog true 0x00ff00ee) = some (["leftover"], false) ∧
    execSummary (ldX2Prog true 0x000b000a) = some (["leftover"], false) ∧
    execSummary (stX2Prog "[tileB+0]" 0x000d000c) = some ([], true) ∧
    execSummary (stX2Prog "[tileB+0]" 0x000b000a) = some ([], false) ∧
    execSummary (stX2Prog "[tileB+0]" 0x000c000d) = some ([], false) ∧
    execSummary (stX2Prog "[tileA+0]" 0x000b000a) = some ([], true) ∧
    execSummary (stX2Prog "[tileA+0]" 0x000d000c) = some ([], false) := by
  repeat (first | refine ⟨?_, ?_⟩ | native_decide)

/-- Closed 3-lane warp (`[0, 1, 5]`): `stmatrix.sync.aligned.m8n8.x1.shared::cta.b16` with lane 5 writing `0x00bb00aa`
and other lanes `0`, followed by lane 5 reading back `[tile+20]`. -/
def stCoordProg (v : Nat) : String :=
  warpLanes [0, 1, 5] "local .shared .align 16 .b8 tile[128];\n"
    ("  mov.u32 %r30, %laneid;\n  setp.eq.u32 %p5, %r30, 5;\n" ++
     "  shl.b32 %r2, %r30, 4;\n  mov.u32 %r3, tile;\n  add.u32 %r3, %r3, %r2;\n" ++
     "  selp.u32 %r4, 0x00bb00aa, 0, %p5;\n" ++
     "  stmatrix.sync.aligned.m8n8.x1.shared::cta.b16 [%r3], {%r4};\n" ++
     "  @!%p5 exit;\n  ld.shared.u32 %r8, [tile+20];\n  st.global.u32 [out0], %r8;\n")
    s!"final out0 = {v}\n"

/-- 8-lane `[0..7]` `stmatrix.x1.trans` whole-program probe (`expect bad`, stopping at witness 1): after `stmatrix.x1.trans`,
lane 0 loads `off` (`34` = row 2 col 1 or `50` = row 3 col 1, both written by lane 5 ≠ lane 0 under `.trans`, racing with
lane 0's `ld.shared.u16`). -/
def stTransRaceProg (off : Nat) : String :=
  let peers := String.join ((List.range 7).map fun k => s!"thread 0 {k + 1}\n  bra W;\n")
  s!"name st-trans-probe\nexpect bad\nblock 32\ndecl .global .u32 out0;\nlocal .shared .align 16 .b8 tile[128];\n" ++
  "thread 0 0\n  W:\n  mov.u32 %r30, %laneid;\n  setp.eq.u32 %p0, %r30, 0;\n" ++
  "  shl.b32 %r2, %r30, 4;\n  mov.u32 %r3, tile;\n  add.u32 %r3, %r3, %r2;\n  mov.u32 %r4, 0;\n" ++
  "  stmatrix.sync.aligned.m8n8.x1.trans.shared::cta.b16 [%r3], {%r4};\n" ++
  s!"  @!%p0 exit;\n  ld.shared.u16 %r8, [tile+{off}];\n" ++
  peers ++ "final out0 = 0\n"

set_option maxHeartbeats 2000000 in
/-- Figure 110 (S:35177–35195): without `.trans`, lane 5 writes row 1 cols 2..3 at `[tile+20]` (`0x00bb00aa`, not `0` or
swapped `0x00aa00bb`); with `.trans`, cross-lane writes reach `[tile+34]` and `[tile+50]` (exact values `0x00aa` and
`0x00bb` decided on `Instr.step` in `step_x4_trans_and_scrutiny`). -/
theorem stmatrix_coord_and_trans :
    summary (stCoordProg 0x00bb00aa) = some ([], true) ∧
    summary (stCoordProg 0x00aa00bb) = some ([], false) ∧
    summary (stCoordProg 0) = some ([], false) ∧
    (witnessSummary (stTransRaceProg 34)).map (·.1.contains "race") = some true ∧
    (witnessSummary (stTransRaceProg 50)).map (·.1.contains "race") = some true := by
  repeat (first | refine ⟨?_, ?_⟩ | native_decide)

/-! ## 4. 16-byte row alignment, `.shared::cta` bounds, absent/exited lanes, and leftover halves -/

/-- Closed 3-lane test (`[0, 1, 7]` when `badLane = 7`, `[0, 2, 8]` when `badLane = 8`) where `badLane` offers
`tile + badOff` on `stmatrix.x1` (`isStore = true`) or `ldmatrix.x1` (`isStore = false`). -/
def alignProg (isStore : Bool) (badLane badOff : Nat) : String :=
  let lanes := if badLane == 8 then [0, 2, 8] else [0, 1, 7]
  warpLanes lanes "local .shared .align 16 .b8 tile[128];\n"
    ("  mov.u32 %r30, %laneid;\n  and.b32 %r1, %r30, 7;\n  shl.b32 %r2, %r1, 4;\n" ++
     "  mov.u32 %r3, tile;\n  add.u32 %r3, %r3, %r2;\n  mov.u32 %r4, 0;\n" ++
     s!"  setp.eq.u32 %p1, %r30, {badLane};\n  mov.u32 %r5, tile;\n  add.u32 %r5, %r5, {badOff};\n" ++
     "  selp.u32 %r6, %r5, %r3, %p1;\n" ++
     (if isStore then "  stmatrix.sync.aligned.m8n8.x1.shared.b16 [%r6], {%r4};\n"
      else "  ldmatrix.sync.aligned.m8n8.x1.shared.b16 {%r7}, [%r6];\n"))
    "final out0 = 0\n"

/-- `.x2` alignment separator on `[0, 2, 8, 10]`: supplier lane 10 (`8 ≤ 10 < 16`) offers misaligned `tileB + 2`. -/
def alignX2Prog : String :=
  warpLanes [0, 2, 8, 10] "local .shared .align 16 .b8 tileA[128];\nlocal .shared .align 16 .b8 tileB[128];\n"
    ("  mov.u32 %r30, %laneid;\n  setp.lt.u32 %p1, %r30, 8;\n  setp.eq.u32 %p10, %r30, 10;\n" ++
     "  and.b32 %r1, %r30, 7;\n  shl.b32 %r2, %r1, 4;\n" ++
     "  mov.u32 %r20, tileA;\n  add.u32 %r20, %r20, %r2;\n" ++
     "  mov.u32 %r21, tileB;\n  add.u32 %r21, %r21, %r2;\n" ++
     "  mov.u32 %r22, tileB;\n  add.u32 %r22, %r22, 2;\n" ++
     "  selp.u32 %r3, %r22, %r21, %p10;\n  selp.u32 %r3, %r20, %r3, %p1;\n" ++
     "  mov.u32 %r4, 0;\n  mov.u32 %r5, 0;\n" ++
     "  stmatrix.sync.aligned.m8n8.x2.shared.b16 [%r3], {%r4, %r5};\n")
    "final out0 = 0\n"

/-- 2-lane (`[0, 1]`) `.trans` test where lane 1 needs absent supplier lanes `2` and `3`. -/
def missingSupplierProg (isStore : Bool) : String :=
  warpLanes [0, 1] "local .shared .align 16 .b8 tile[128];\n"
    ("  mov.u32 %r30, %laneid;\n  shl.b32 %r2, %r30, 4;\n  mov.u32 %r3, tile;\n  add.u32 %r3, %r3, %r2;\n" ++
     "  mov.u32 %r4, 0;\n" ++
     (if isStore then "  stmatrix.sync.aligned.m8n8.x1.trans.shared.b16 [%r3], {%r4};\n"
      else "  ldmatrix.sync.aligned.m8n8.x1.trans.shared.b16 {%r5}, [%r3];\n"))
    "final out0 = 0\n"

/-- 2-lane (`[0, 1]`) test where lane 1 exits before `ldmatrix.x1` (`D-EX`). -/
def exitedLaneProg : String :=
  warpLanes [0, 1] "local .shared .align 16 .b8 tile[128];\n"
    ("  mov.u32 %r30, %laneid;\n  setp.eq.u32 %p1, %r30, 1;\n  @%p1 exit;\n" ++
     "  mov.u32 %r3, tile;\n  ldmatrix.sync.aligned.m8n8.x1.shared.b16 {%r4}, [%r3];\n")
    "final out0 = 0\n"

/-- 2-lane (`[0, 1]`) leftover-shared test writing `0x00020001` to global `scratch` and checking `out0 = 0x00020001`. -/
def leftoverDistinctHalvesProg : String :=
  warpLanes [0, 1] "decl .global .u32 scratch;\nlocal .shared .align 16 .b8 tile[128];\n"
    ("  mov.u32 %r30, %laneid;\n  setp.eq.u32 %p0, %r30, 0;\n  @%p0 st.global.u32 [scratch], 0x00020001;\n" ++
     "  shl.b32 %r2, %r30, 4;\n  mov.u32 %r3, tile;\n  add.u32 %r3, %r3, %r2;\n" ++
     "  ldmatrix.sync.aligned.m8n8.x1.shared.b16 {%r4}, [%r3];\n  @%p0 st.global.u32 [out0], %r4;\n")
    "final out0 = 0x00020001\n"

set_option maxHeartbeats 4000000 in
/-- Alignment, bounds, absent/exited warp lanes, and leftover cross-half proposals:
- supplier lane 7 offering `tile + 2` or `tile + 128` on `.x1`, and supplier lane 10 (`8 ≤ 10 < 16`) offering `tileB + 2`
  on `.x2` (separating `8 * n ≤ q` from `8 ≤ q` in `Env.matrixOk`), are `"undefined"`;
- unused lane 8 offering `tile + 2` on `.x1` causes no `"undefined"` fault (higher lanes' addresses are unused above
  sm_75, S:34871–34915, S:34919–34921; `Env.matrixOk`);
- an absent supplier lane (`[0, 1]` on `.trans`, needing lanes `2, 3`) faults as `"undefined"` on both `ldmatrix` and
  `stmatrix`;
- a launched lane exiting before `ldmatrix` leaves its warp mate hanging at `syncEvs` (`["hang"]`, `D-EX`);
- leftover shared memory admits `0x00020001` (`lo = 1, hi = 2`, `ldMatrixChoices`). -/
theorem matrix_alignment_bounds_and_suppliers :
    (summary (alignProg false 7 2)).map (·.1.contains "undefined") = some true ∧
    (summary (alignProg true 7 2)).map (·.1) = some ["undefined"] ∧
    (summary (alignProg false 7 128)).map (·.1.contains "undefined") = some true ∧
    summary (alignProg false 8 2) = some (["leftover"], true) ∧
    summary (alignProg true 8 2) = some ([], true) ∧
    (execSummary alignX2Prog).map (·.1) = some ["undefined"] ∧
    (summary (missingSupplierProg false)).map (·.1.contains "undefined") = some true ∧
    (summary (missingSupplierProg true)).map (·.1) = some ["undefined"] ∧
    summary exitedLaneProg = some (["hang"], false) ∧
    summary leftoverDistinctHalvesProg = some (["leftover"], true) := by
  repeat (first | refine ⟨?_, ?_⟩ | native_decide)

/-! ## 5. `.sync.aligned` warp convergence and predicate guards -/

/-- 2-lane warp (`[0, 1]`) testing `"same"` (converged at one site), `"twoLd"` (two `ldmatrix` sites), `"ldVsSt"`
(`ldmatrix` vs `stmatrix` at two lines), `"splitGuard"` (`@!%p2` false on lane 1 only), and `"uniformFalse"`
(guard false on all lanes). -/
def convergeProg (mode : String) : String :=
  let tail :=
    if mode == "same" then
      "  stmatrix.sync.aligned.m8n8.x1.shared.b16 [%r3], {%r4};\n"
    else if mode == "twoLd" then
      "  @%p2 bra ALT;\n  ldmatrix.sync.aligned.m8n8.x1.shared.b16 {%r5}, [%r3];\n  bra END;\n" ++
      "  ALT:\n  ldmatrix.sync.aligned.m8n8.x1.shared.b16 {%r5}, [%r3];\n  END:\n"
    else if mode == "ldVsSt" then
      "  @%p2 bra ALT;\n  ldmatrix.sync.aligned.m8n8.x1.shared.b16 {%r5}, [%r3];\n  bra END;\n" ++
      "  ALT:\n  stmatrix.sync.aligned.m8n8.x1.shared.b16 [%r3], {%r4};\n  END:\n"
    else if mode == "splitGuard" then
      "  @!%p2 stmatrix.sync.aligned.m8n8.x1.shared.b16 [%r3], {%r4};\n"
    else
      "  setp.eq.u32 %p9, %r4, 1;\n  @%p9 stmatrix.sync.aligned.m8n8.x1.shared.b16 [%r3], {%r4};\n"
  warpLanes [0, 1] "local .shared .align 16 .b8 tile[128];\n"
    ("  mov.u32 %r30, %laneid;\n  setp.eq.u32 %p2, %r30, 1;\n  and.b32 %r1, %r30, 7;\n  shl.b32 %r2, %r1, 4;\n" ++
     s!"  mov.u32 %r3, tile;\n  add.u32 %r3, %r3, %r2;\n  mov.u32 %r4, 0;\n{tail}")
    "final out0 = 0\n"

set_option maxHeartbeats 2000000 in
/-- `.sync.aligned` requires every warp lane arriving at an instance to execute the same instruction at one site
(`MeetOk`, D-WARP, `syncEvs`, D-EX, S:34854–34860, S:35111–35117): diverging across two sites or across
`ldmatrix` and `stmatrix` is undefined; a split guard hangs at `syncEvs`; a uniformly false guard is clean. -/
theorem matrix_aligned_convergence :
    summary (convergeProg "same") = some ([], true) ∧
    (summary (convergeProg "twoLd")).map (·.1.contains "undefined") = some true ∧
    (summary (convergeProg "ldVsSt")).map (·.1.contains "undefined") = some true ∧
    summary (convergeProg "splitGuard") = some (["hang"], false) ∧
    summary (convergeProg "uniformFalse") = some ([], true) := by
  repeat (first | refine ⟨?_, ?_⟩ | native_decide)

/-! ## 6. Weak memory operations -/

/-- 2-lane warp (`[0, 1]`): lane 1 writes `0x00030002` to `[tile+0..7]`, optionally executes `bar.warp.sync 0xffffffff;`
(`synced`), and both lanes execute `ldmatrix.x1`; lane 0 stores `%r5` to `out0`. -/
def ldWeakProg (synced : Bool) (v : Nat) : String :=
  warpLanes [0, 1] "local .shared .align 16 .b8 tile[128];\n"
    ("  mov.u32 %r30, %laneid;\n  setp.eq.u32 %p0, %r30, 0;\n  setp.eq.u32 %p2, %r30, 1;\n" ++
     "  @%p2 st.shared.u32 [tile+0], 0x00030002;\n  @%p2 st.shared.u32 [tile+4], 0x00030002;\n" ++
     (if synced then "  bar.warp.sync 0xffffffff;\n" else "") ++
     "  shl.b32 %r2, %r30, 4;\n  mov.u32 %r3, tile;\n  add.u32 %r3, %r3, %r2;\n" ++
     "  ldmatrix.sync.aligned.m8n8.x1.shared.b16 {%r5}, [%r3];\n  @%p0 st.global.u32 [out0], %r5;\n")
    s!"final out0 = {v}\n"

/-- 2-lane warp (`[0, 1]`): both lanes execute `stmatrix.x1` with lane 0 writing `0x00030002` to `[tile+0]`, optionally
execute `bar.warp.sync 0xffffffff;` (`synced`), and `readerLane` loads `[tile+0]` with `ld.shared.u32`. -/
def stWeakProg (synced : Bool) (readerLane v : Nat) : String :=
  warpLanes [0, 1] "local .shared .align 16 .b8 tile[128];\n"
    ("  mov.u32 %r30, %laneid;\n  setp.eq.u32 %p0, %r30, 0;\n" ++
     s!"  setp.eq.u32 %p3, %r30, {readerLane};\n" ++
     "  shl.b32 %r2, %r30, 4;\n  mov.u32 %r3, tile;\n  add.u32 %r3, %r3, %r2;\n" ++
     "  selp.u32 %r4, 0x00030002, 0, %p0;\n  stmatrix.sync.aligned.m8n8.x1.shared.b16 [%r3], {%r4};\n" ++
     (if synced then "  bar.warp.sync 0xffffffff;\n" else "") ++
     "  @!%p3 exit;\n  ld.shared.u32 %r8, [tile+0];\n  st.global.u32 [out0], %r8;\n")
    s!"final out0 = {v}\n"

set_option maxHeartbeats 4000000 in
/-- `ldmatrix` and `stmatrix` are weak memory operations whose `.sync` orders no memory across lanes (S:34854–34855,
S:34959, S:35111–35112, S:35197): without `bar.warp.sync`, cross-lane `st.shared → ldmatrix` and `stmatrix → ld.shared`
race and admit the stale/leftover `0`; with `bar.warp.sync`, both are completely clean and forbid `0`; lane 0 reading
its own `stmatrix` write at `[tile+0]` without `bar.warp.sync` is ordered in program order (`MorallyStrong`) and forbids
`0`. -/
theorem matrix_weak_memory :
    (summary (ldWeakProg false 0)).map (fun (fs, ok) => (fs.contains "race", ok)) = some (true, true) ∧
    summary (ldWeakProg true 0x00030002) = some ([], true) ∧
    summary (ldWeakProg true 0) = some ([], false) ∧
    (summary (stWeakProg false 1 0)).map (fun (fs, ok) => (fs.contains "race", ok)) = some (true, true) ∧
    summary (stWeakProg true 1 0x00030002) = some ([], true) ∧
    summary (stWeakProg true 1 0) = some ([], false) ∧
    summary (stWeakProg false 0 0x00030002) = some ([], true) ∧
    summary (stWeakProg false 0 0) = some ([], false) := by
  repeat (first | refine ⟨?_, ?_⟩ | native_decide)

#print axioms matrix_parse_and_refusals
#print axioms coord_bijection
#print axioms step_x4_trans_and_scrutiny
#print axioms ldmatrix_coord_and_laneid
#print axioms matrix_x2_noncontiguous_and_order
#print axioms stmatrix_coord_and_trans
#print axioms matrix_alignment_bounds_and_suppliers
#print axioms matrix_aligned_convergence
#print axioms matrix_weak_memory

/-! ## 7. `mma.sync.aligned`: launch `arch`, named refusals, `D15`/`D37` steps, and separating programs -/

def mmaOne (archLine body : String) : String :=
  s!"name mma-parse\nexpect allowed\n{archLine}block 32\ndecl .global .u32 out0;\nthread 0 0\n" ++
  "  mov.u32 %r0, 0;\n  mov.u32 %r1, 0;\n  mov.u32 %r2, 0;\n  mov.u32 %r3, 0;\n  mov.u64 %rd0, 0;\n" ++
  s!"{body}  st.global.u32 [out0], %r0;\nfinal out0 = 0\n"

/-- Measured `mma.sync` paths decode across `arch ∈ {80, 90, 103}` (including reordered qualifiers), the B300's
m16n8k8 16-bit and FP8 ones on `arch 103` and the integer ones on each (T1622); a path unmeasured on the launch
architecture (`arch 100`, m16n8k8 `.f16` on `arch 80`, FP8 on `arch 90`, integers on `arch 86`), `arch 75` (the target
`sm_75`, as every arch of 75 or below, `Front.checkTarget`) and unmeasured legal PTX forms (including
`.f64` off `.m8n8k4`, `.kind`) are refused by name; a missing `.sync` or `.aligned`, or a fragment of the wrong size, is
not read. -/
theorem mma_parse_and_refusals :
    decodes (mmaOne "" "  mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32 {%r0, %r1, %r2, %r3}, {%r0, %r0, %r0, %r0}, {%r0, %r0}, {%r0, %r1, %r2, %r3};\n") = true ∧
    decodes (mmaOne "arch 80\n" "  mma.sync.aligned.m16n8k16.row.col.f16.f16.f16.f16 {%r0, %r1}, {%r0, %r0, %r0, %r0}, {%r0, %r0}, {%r0, %r1};\n") = true ∧
    decodes (mmaOne "arch 90\n" "  mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f32 {%r0, %r1, %r2, %r3}, {%r0, %r0, %r0, %r0}, {%r0, %r0}, {%r0, %r1, %r2, %r3};\n") = true ∧
    decodes (mmaOne "arch 80\n" "  mma.sync.aligned.row.col.m16n8k8.f32.tf32.tf32.f32 {%r0, %r1, %r2, %r3}, {%r0, %r0, %r0, %r0}, {%r0, %r0}, {%r0, %r1, %r2, %r3};\n") = true ∧
    refusedWith "mma.sync path unmeasured on arch 100"
      (mmaOne "arch 100\n" "  mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32 {%r0, %r1, %r2, %r3}, {%r0, %r0, %r0, %r0}, {%r0, %r0}, {%r0, %r1, %r2, %r3};\n") = true ∧
    refusedWith "arch 75 (sm_75 and below"
      (mmaOne "arch 75\n" "  mma.sync.aligned.m16n8k16.row.col.f16.f16.f16.f16 {%r0, %r1}, {%r0, %r0, %r0, %r0}, {%r0, %r0}, {%r0, %r1};\n") = true ∧
    refusedWith "mma.sync path unmeasured on arch 80"
      (mmaOne "arch 80\n" "  mma.sync.aligned.m16n8k8.row.col.f32.f16.f16.f32 {%r0, %r1, %r2, %r3}, {%r0, %r0}, {%r0}, {%r0, %r1, %r2, %r3};\n") = true ∧
    decodes (mmaOne "" "  mma.sync.aligned.m16n8k8.row.col.f32.f16.f16.f32 {%r0, %r1, %r2, %r3}, {%r0, %r0}, {%r0}, {%r0, %r1, %r2, %r3};\n") = true ∧
    refusedWith "mma.sync of a shape and types no path computes"
      (mmaOne "" "  mma.sync.aligned.m16n8k8.row.col.f64.f64.f64.f64 {%rd0, %rd0, %rd0, %rd0}, {%rd0, %rd0, %rd0, %rd0}, {%rd0, %rd0}, {%rd0, %rd0, %rd0, %rd0};\n") = true ∧
    refusedWith "mma.sync of a shape and types no path computes"
      (mmaOne "" "  mma.sync.aligned.m16n8k8.row.col.f64.f64.f64.f64.rn {%rd0, %rd0, %rd0, %rd0}, {%rd0, %rd0, %rd0, %rd0}, {%rd0, %rd0}, {%rd0, %rd0, %rd0, %rd0};\n") = true ∧
    refusedWith "mma.sync .f64 rounding other than .rn"
      (mmaOne "" "  mma.sync.aligned.m16n8k8.row.col.f64.f64.f64.f64.rz {%rd0, %rd0, %rd0, %rd0}, {%rd0, %rd0, %rd0, %rd0}, {%rd0, %rd0}, {%rd0, %rd0, %rd0, %rd0};\n") = true ∧
    decodes (mmaOne "" "  mma.sync.aligned.m16n8k32.row.col.f32.e4m3.e5m2.f32 {%r0, %r1, %r2, %r3}, {%r0, %r0, %r0, %r0}, {%r0, %r0}, {%r0, %r1, %r2, %r3};\n") = true ∧
    refusedWith "mma.sync path unmeasured on arch 90"
      (mmaOne "arch 90\n" "  mma.sync.aligned.m16n8k32.row.col.f32.e4m3.e5m2.f32 {%r0, %r1, %r2, %r3}, {%r0, %r0, %r0, %r0}, {%r0, %r0}, {%r0, %r1, %r2, %r3};\n") = true ∧
    refusedWith "mma.sync with a .kind"
      (mmaOne "" "  mma.sync.aligned.m16n8k32.row.col.kind::f8f6f4.f32.e4m3.e4m3.f32 {%r0, %r1, %r2, %r3}, {%r0, %r0, %r0, %r0}, {%r0, %r0}, {%r0, %r1, %r2, %r3};\n") = true ∧
    decodes (mmaOne "arch 90\n" "  mma.sync.aligned.m16n8k16.row.col.s32.s8.s8.s32 {%r0, %r1, %r2, %r3}, {%r0, %r0}, {%r0}, {%r0, %r1, %r2, %r3};\n") = true ∧
    refusedWith "mma.sync path unmeasured on arch 86"
      (mmaOne "arch 86\n" "  mma.sync.aligned.m16n8k16.row.col.s32.s8.s8.s32 {%r0, %r1, %r2, %r3}, {%r0, %r0}, {%r0}, {%r0, %r1, %r2, %r3};\n") = true ∧
    decodes (mmaOne "" "  mma.sync.aligned.m16n8k32.row.col.s32.u4.u4.s32 {%r0, %r1, %r2, %r3}, {%r0, %r0}, {%r0}, {%r0, %r1, %r2, %r3};\n") = true ∧
    refusedWith "mma.sync of another shape"
      (mmaOne "" "  mma.sync.aligned.m16n8k128.row.col.s32.b1.b1.s32.and.popc {%r0, %r1, %r2, %r3}, {%r0, %r0}, {%r0}, {%r0, %r1, %r2, %r3};\n") = true ∧
    refusedWith "mma.sync with a .kind"
      (mmaOne "" "  mma.sync.aligned.m16n8k64.row.col.kind::mxf4.block_scale.scale_vec::2X.f32.e2m1.e2m1.f32.ue8m0 {%r0, %r1, %r2, %r3}, {%r0, %r0, %r0, %r0}, {%r0, %r0}, {%r0, %r1, %r2, %r3}, %r0, {0, 0}, %r0, {0, 0};\n") = true ∧
    refusedWith "mma.sp"
      (mmaOne "" "  mma.sp.sync.aligned.m16n8k32.row.col.f32.f16.f16.f32 {%r0, %r1, %r2, %r3}, {%r0, %r0, %r0, %r0}, {%r0, %r0, %r0, %r0}, {%r0, %r1, %r2, %r3}, %r0, 0x0;\n") = true ∧
    refusedWith "wmma" (mmaOne "" "  wmma.mma.sync.aligned.row.col.m16n16k16.f32.f32 {%r0}, {%r0}, {%r0}, {%r0};\n") = true ∧
    refusedWith "wgmma" (mmaOne "" "  wgmma.commit_group.sync.aligned;\n") = true ∧
    refusedWith "movmatrix" (mmaOne "" "  movmatrix.sync.aligned.m8n8.trans.b16 %r0, %r1;\n") = true ∧
    malformed
      (mmaOne "" "  mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32 {%r0, %r1}, {%r0, %r0, %r0, %r0}, {%r0, %r0}, {%r0, %r1, %r2, %r3};\n") = true ∧
    malformed (mmaOne "" "  mma.aligned.m16n8k16.row.col.f32.f16.f16.f32 {%r0, %r1, %r2, %r3}, {%r0, %r0, %r0, %r0}, {%r0, %r0}, {%r0, %r1, %r2, %r3};\n") = true ∧
    malformed (mmaOne "" "  mma.sync.m16n8k16.row.col.f32.f16.f16.f32 {%r0, %r1, %r2, %r3}, {%r0, %r0, %r0, %r0}, {%r0, %r0}, {%r0, %r1, %r2, %r3};\n") = true := by
  repeat (first | refine ⟨?_, ?_⟩ | native_decide)

/-- Kept witness: `.col.row` at `.m16n8k16`, which PTX's syntax does not give (only `.row.col`, S:34113–34125) and ptxas
rejects ("Illegal alayout '.col'"), is read as `.row.col` (`.row` and `.col` are A's and B's only layouts at this
shape). No text ptxas accepts is read differently. -/
theorem mma_col_row_read : decodes (mmaOne "" "  mma.sync.aligned.m16n8k16.col.row.f32.f16.f16.f32 {%r0, %r1, %r2, %r3}, {%r0, %r0, %r0, %r0}, {%r0, %r0}, {%r0, %r1, %r2, %r3};\n") = true := by
  native_decide

/-- A launch has one architecture: a file giving `arch` twice is refused (`Front.readLitmus`), where the first or the last line
winning would decode it; one `arch` line decodes. -/
theorem two_arch_refused :
    (match Front.readLitmus (mmaOne "arch 80\narch 90\n" "") with
     | .error e => e == "an arch given twice" | .ok _ => false) = true ∧
    decodes (mmaOne "arch 90\n" "") = true := by
  constructor <;> native_decide

def envMma (arch lanes t : Nat) (i : Instr (Fin 4)) : Env (Fin 4) Nat :=
  { code := [(none, i), (none, .exit)], tid := t, wgLanes := lanes, ctaSize := 32, cluSize := 32,
    locate := fun _ _ _ => none, bar := fun b => 100 + b.val, round := fun m => m,
    meet := fun k => 200 + k, arch := arch }

def pack6 (ws : List Nat) : Nat := ws.foldr (fun x a => bits x 0 32 + 2 ^ 32 * a) 0

def fullWarpMma (arch : Nat) (body finals : String) : String :=
  let peers := String.join ((List.range 31).map fun k => s!"thread 0 {k + 1}\n  bra W;\n")
  s!"name mma-warp\nexpect allowed\narch {arch}\nblock 32\ndecl .global .u32 out0;\ndecl .global .u32 out1;\n" ++
  s!"thread 0 0\n  W:\n  mov.u32 %r30, %laneid;\n  setp.eq.u32 %p0, %r30, 0;\n{body}{peers}{finals}"

set_option maxHeartbeats 4000000 in
/-- Step-level and fast whole-program checks for `mma.sync.aligned`:
1. **`D37` pair (`T493`)**: nonfinite `C[0,0]` (`0x7f800000` in `.f32`, `0x7c00` in packed `.f16x2`) leaves `D[0,0]` open
   to `0x12345678` / `0x1234` while holding finite sibling `D[0,1]` exact (`0x3f800000` / `0x3c00`); replacing `C[0,0]`
   with finite `1.0` rejects `0x12345678` / `0x1234`; `mmaSyncChoices` unpacks `0x1234` from `0x3c001234`;
2. **V2 (`d1`/`d2` and `a0`/`a1`, `T017`/`T058`)**: `A[0,0]=2`, `A[8,0]=5`, `B[0,0]=2`, `B[0,1]=3` produces
   `[4.0f, 6.0f, 10.0f, 15.0f]`, rejecting `d1 ↔ d2` swap and `a1 → a0` collapse;
3. **The `.f16` join of `T298` and `T945`**, on operands of our own: `2048.0 + 1.0 + 1.0` yields `0x00006800` at `arch 80` and `0x00006801` at `arch 103`
   (refuting the other architecture's result on each);
4. **`.bf16`, `.tf32` (`d = c`), and `KLaunch.arch`**: `.bf16` `16 · 1 · 2 = 32.0f` (`0x42000000`); `.tf32` (Figures 75 to
   77's layout, S:33078–33247) with `A[0,0] = 2` (`0x40000001` truncates to it), `A[8,0] = 5`, `A[0,4] = 7`, `B[0,0] = 2`,
   `B[4,0] = 1`, `B[0,1] = 3`, `C[0,0] = 1` gives `[12, 6, 10, 15]`: another value with B transposed, `a1 ↔ a2` or
   `d1 ↔ d2`; and `KLaunch` forwards `arch := 80` into `Env.arch`;
5. **Missing and exited lanes**: lane 3, part of whose column 7 of `B` lane 31 holds, faults where lane 31 is absent
   (`s.fault = true`, `["undefined"]`), and an exited warp lane hangs at `syncEvs` (`["hang"]`, `D-EX`). -/
theorem mma_step_and_programs :
    (let iF32 : Instr (Fin 4) := .mmaSync 16 16 Float.f16 Float.f16 Float.f32 false [0, 1, 2, 3] [.imm 0, .imm 0, .imm 0, .imm 0] [.imm 0, .imm 0]
       [.imm 0x7f800000, .imm 0x3f800000, .imm 0, .imm 0]
     let iFin : Instr (Fin 4) := .mmaSync 16 16 Float.f16 Float.f16 Float.f32 false [0, 1, 2, 3] [.imm 0, .imm 0, .imm 0, .imm 0] [.imm 0, .imm 0]
       [.imm 0x3f800000, .imm 0x3f800000, .imm 0, .imm 0]
     let zInst : Offers := fun _ => some ⟨0, 0⟩
     ((Instr.step (envMma 80 full 0 iF32) {} iF32 (mtOf zInst, [0x12345678, 0x3f800000, 0, 0])).map
       fun (_, s) => [0, 1, 2, 3].map s.regs) == some [some 0x12345678, some 0x3f800000, some 0, some 0] &&
     (Instr.step (envMma 80 full 0 iF32) {} iF32 (mtOf zInst, [0x12345678, 0x12345678, 0, 0])).isNone &&
     (Instr.step (envMma 80 full 0 iFin) {} iFin (mtOf zInst, [0x12345678, 0x3f800000, 0, 0])).isNone) = true ∧
    (let iF16 : Instr (Fin 4) := .mmaSync 16 16 Float.f16 Float.f16 Float.f16 false [0, 1] [.imm 0, .imm 0, .imm 0, .imm 0] [.imm 0, .imm 0]
       [.imm 0x3c007c00, .imm 0]
     let zInst : Offers := fun _ => some ⟨0, 0⟩
     ((Instr.step (envMma 80 full 0 iF16) {} iF16 (mtOf zInst, [0x1234, 0x3c00, 0, 0])).map
       fun (_, s) => s.regs 0) == some (some 0x3c001234) &&
     (Instr.step (envMma 80 full 0 iF16) {} iF16 (mtOf zInst, [0x1234, 0x5678, 0, 0])).isNone &&
     ((mmaSyncChoices (envMma 80 full 0 iF16) {} 16 16 Float.f16 Float.f16 Float.f16 false [.imm 0x3c007c00, .imm 0] (mtOf zInst) [0x3c001234]).1.any
       fun (_, ws) => ws == [0x1234, 0x3c00, 0, 0])) = true ∧
    (let iV2 : Instr (Fin 4) := .mmaSync 16 16 Float.f16 Float.f16 Float.f32 false [0, 1, 2, 3] [.imm 0x4000, .imm 0x4500, .imm 0, .imm 0]
       [.imm 0x4000, .imm 0] [.imm 0, .imm 0, .imm 0, .imm 0]
     let v2Inst : Offers := fun q =>
       if q.val == 0 then some ⟨0, pack6 [0x4000, 0x4500, 0, 0, 0x4000, 0]⟩
       else if q.val == 4 then some ⟨0, pack6 [0, 0, 0, 0, 0x4200, 0]⟩
       else some ⟨0, 0⟩
     ((Instr.step (envMma 80 full 0 iV2) {} iV2 (mtOf v2Inst, [0x40800000, 0x40c00000, 0x41200000, 0x41700000])).map
       fun (_, s) => [0, 1, 2, 3].map s.regs) ==
         some [some 0x40800000, some 0x40c00000, some 0x41200000, some 0x41700000] &&
     (Instr.step (envMma 80 full 0 iV2) {} iV2 (mtOf v2Inst, [0x40800000, 0x41200000, 0x40c00000, 0x41700000])).isNone &&
     (Instr.step (envMma 80 full 0 iV2) {} iV2 (mtOf v2Inst, [0x40800000, 0x40c00000, 0x40800000, 0x40c00000])).isNone) = true ∧
    (let iJoin : Instr (Fin 4) := .mmaSync 16 16 Float.f16 Float.f16 Float.f16 false [0, 1] [.imm 0x3c00, .imm 0, .imm 0x3c00, .imm 0]
       [.imm 0x3c00, .imm 0x3c00] [.imm 0x6800, .imm 0]
     let jInst : Offers := fun q =>
       if q.val == 0 then some ⟨0, pack6 [0x3c00, 0, 0x3c00, 0, 0x3c00, 0x3c00]⟩ else some ⟨0, 0⟩
     ((Instr.step (envMma 80 full 0 iJoin) {} iJoin (mtOf jInst, [0x6800, 0, 0, 0])).map fun (_, s) => s.regs 0) ==
       some (some 0x00006800) &&
     (Instr.step (envMma 80 full 0 iJoin) {} iJoin (mtOf jInst, [0x6801, 0, 0, 0])).isNone &&
     ((Instr.step (envMma 103 full 0 iJoin) {} iJoin (mtOf jInst, [0x6801, 0, 0, 0])).map fun (_, s) => s.regs 0) ==
       some (some 0x00006801) &&
     (Instr.step (envMma 103 full 0 iJoin) {} iJoin (mtOf jInst, [0x6800, 0, 0, 0])).isNone) = true ∧
    (let iBf : Instr (Fin 4) := .mmaSync 16 16 Float.bf16 Float.bf16 Float.f32 false [0, 1, 2, 3]
       [.imm 0x3f803f80, .imm 0x3f803f80, .imm 0x3f803f80, .imm 0x3f803f80]
       [.imm 0x40004000, .imm 0x40004000] [.imm 0, .imm 0, .imm 0, .imm 0]
     let bfInst : Offers := fun _ => some ⟨0, pack6 [0x3f803f80, 0x3f803f80, 0x3f803f80, 0x3f803f80, 0x40004000, 0x40004000]⟩
     let iTf : Instr (Fin 4) := .mmaSync 16 8 Float.tf32 Float.tf32 Float.f32 false [0, 1, 2, 3] [.imm 0x40000001, .imm 0x40a00000, .imm 0x40e00000, .imm 0]
       [.imm 0x40000000, .imm 0x3f800000] [.reg 0, .reg 1, .reg 2, .reg 3]
     let tfInst : Offers := fun q =>
       if q.val == 0 then some ⟨0, pack6 [0x40000001, 0x40a00000, 0x40e00000, 0, 0x40000000, 0x3f800000]⟩
       else if q.val == 4 then some ⟨0, pack6 [0, 0, 0, 0, 0x40400000, 0]⟩
       else some ⟨0, 0⟩
     let sTf := (((({} : TState (Fin 4)).set 0 0x3f800000).set 1 0).set 2 0).set 3 0
     ((Instr.step (envMma 80 full 0 iBf) {} iBf (mtOf bfInst, [0x42000000, 0x42000000, 0x42000000, 0x42000000])).map
       fun (_, s) => s.regs 0) == some (some 0x42000000) &&
     ((Instr.step (envMma 80 full 0 iTf) sTf iTf (mtOf tfInst, [0x41400000, 0x40c00000, 0x41200000, 0x41700000])).map
       fun (_, s) => [0, 1, 2, 3].map s.regs) ==
         some [some 0x41400000, some 0x40c00000, some 0x41200000, some 0x41700000]) = true ∧
    (let ktxt := ".version 9.4\n.target sm_80\n.address_size 64\n.visible .entry k()\n{\n  ret;\n}\n"
     match Front.decodeKernelText ktxt with
     | .ok d =>
       let ℓ80 : Front.KLaunch := { grid := (1, 1, 1), block := (32, 1, 1), dyn := 0, args := [], allocs := [], arch := 80 }
       let ℓDef : Front.KLaunch := { grid := (1, 1, 1), block := (32, 1, 1), dyn := 0, args := [], allocs := [] }
       (ℓ80.env d 0 0).arch == 80 && (ℓDef.env d 0 0).arch == 103
     | .error _ => false) = true ∧
    (let iZ : Instr (Fin 4) := .mmaSync 16 16 Float.f16 Float.f16 Float.f32 false [0, 1, 2, 3] [.imm 0, .imm 0, .imm 0, .imm 0] [.imm 0, .imm 0]
       [.imm 0, .imm 0, .imm 0, .imm 0]
     let zInst : Offers := fun q => if q.val == 31 then none else some ⟨0, 0⟩
     ((Instr.step (envMma 80 (full - 2 ^ 31) 3 iZ) {} iZ (mtOf zInst, [0, 0, 0, 0])).map
       fun (r, s) => (r.own.length, s.fault, s.regs 0)) == some (2, true, none)) = true ∧
    witnessSummary (fullWarpMma 80
      ("  mov.u32 %r1, 0;\n  selp.u32 %r7, 0x3c007c00, 0, %p0;\n  mov.u32 %r8, 0;\n" ++
       "  mma.sync.aligned.m16n8k16.row.col.f16.f16.f16.f16 {%r9, %r10}, {%r1, %r1, %r1, %r1}, {%r1, %r1}, {%r7, %r8};\n" ++
       "  @%p0 st.global.u32 [out0], %r9;\n") "final out0 = 0x3c001234\n") = some ([], true) ∧
    witnessSummary (fullWarpMma 80
      ("  selp.u32 %r1, 0x00003c00, 0, %p0;\n  mov.u32 %r2, 0;\n  selp.u32 %r3, 0x00003c00, 0, %p0;\n" ++
       "  selp.u32 %r5, 0x00003c00, 0, %p0;\n  selp.u32 %r6, 0x00003c00, 0, %p0;\n  selp.u32 %r7, 0x00006800, 0, %p0;\n" ++
       "  mma.sync.aligned.m16n8k16.row.col.f16.f16.f16.f16 {%r9, %r10}, {%r1, %r2, %r3, %r2}, {%r5, %r6}, {%r7, %r2};\n" ++
       "  @%p0 st.global.u32 [out0], %r9;\n") "final out0 = 0x00006800\n") = some ([], true) ∧
    summary (warpLanes [0, 1] ""
      "  mov.u32 %r1, 0;\n  mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32 {%r2, %r3, %r4, %r5}, {%r1, %r1, %r1, %r1}, {%r1, %r1}, {%r1, %r1, %r1, %r1};\n"
      "final out0 = 0\n") = some (["undefined"], true) ∧
    summary (warpLanes [0, 1] ""
      ("  mov.u32 %r30, %laneid;\n  setp.eq.u32 %p1, %r30, 1;\n  @%p1 exit;\n  mov.u32 %r1, 0;\n" ++
       "  mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32 {%r2, %r3, %r4, %r5}, {%r1, %r1, %r1, %r1}, {%r1, %r1}, {%r1, %r1, %r1, %r1};\n")
      "final out0 = 0\n") = some (["hang"], false) := by
  repeat (first | refine ⟨?_, ?_⟩ | native_decide)

/-- `mma.sync.m8n8k4.f64` (T1622) from 64-bit registers, one element each (S:32493–32580): lane 0's row 0 of D takes
A's row 0 from lanes 0–3 and B's columns 0 and 1 from lanes 0–3 and 4–7. 1 + 2^-53 + 2^-53 ties to even at each step
of the chain of fused multiply-adds (1.0; the reversed chain gives 1 + 2^-52), and B[0,1] = 2 gives D[0,1] = 2; the
path has no function on `arch 80` (D15). -/
theorem mma_f64_step :
    let one := 0x3ff0000000000000
    let u := 0x3ca0000000000000
    let i : Instr (Fin 4) := .mmaSync 8 4 Float.f64 Float.f64 Float.f64 false [0, 1] [.imm one] [.imm one] [.imm 0, .imm 0]
    let ins : Offers := fun q =>
      if q.val == 0 then some ⟨0, one + 2 ^ 64 * one⟩
      else if q.val == 1 || q.val == 2 then some ⟨0, u + 2 ^ 64 * one⟩
      else if q.val == 4 then some ⟨0, 2 ^ 64 * 0x4000000000000000⟩
      else some ⟨0, 0⟩
    ((Instr.step (envMma 103 full 0 i) {} i (mtOf ins, [one, 0x4000000000000000])).map fun (_, s) => [0, 1].map s.regs) ==
      some [some one, some 0x4000000000000000] &&
    (Instr.step (envMma 103 full 0 i) {} i (mtOf ins, [one + 1, 0x4000000000000000])).isNone &&
    (Instr.step (envMma 80 full 0 i) {} i (mtOf ins, [one, 0x4000000000000000])).isNone = true := by
  native_decide

/-- `mma.sync`s whose A row is 128 bits (T1622): m16n8k8 at `.f16` into `.f32`, A in two registers and B in one, and
m8n8k16 at `.s8`, A and B in one each (S:33078–33460). Every lane offers its registers all 1.0 halves (`0x3C003C00`)
or all 1 bytes (`0x01010101`), so each element of D is K: 8.0 and 16. Wrong reading separated: B read from the
register after a 256-bit row's A (past the offer, D 0). -/
theorem mma_rows128_step :
    let h := 0x3C003C00
    let i : Instr (Fin 4) := .mmaSync 16 8 Float.f16 Float.f16 Float.f32 false [0, 1, 2, 3] [.imm h, .imm h] [.imm h]
      [.imm 0, .imm 0, .imm 0, .imm 0]
    let ins : Offers := fun _ => some ⟨0, h + 2 ^ 32 * h + 2 ^ 64 * h⟩
    let b := 0x01010101
    let j : Instr (Fin 4) := .mmaSync 8 16 (.int true 8) (.int true 8) Numerics.s32 false [0, 1] [.imm b] [.imm b]
      [.imm 0, .imm 0]
    let jns : Offers := fun _ => some ⟨0, b + 2 ^ 32 * b⟩
    ((Instr.step (envMma 103 full 0 i) {} i (mtOf ins, List.replicate 4 0x41000000)).map fun (_, s) =>
      [0, 1, 2, 3].map s.regs) == some (List.replicate 4 (some 0x41000000)) &&
    (Instr.step (envMma 103 full 0 i) {} i (mtOf ins, List.replicate 4 0)).isNone &&
    ((Instr.step (envMma 103 full 0 j) {} j (mtOf jns, [16, 16])).map fun (_, s) => [0, 1].map s.regs) ==
      some [some 16, some 16] &&
    (Instr.step (envMma 103 full 0 j) {} j (mtOf jns, [0, 0])).isNone = true := by
  native_decide

#print axioms mma_parse_and_refusals
#print axioms two_arch_refused
#print axioms mma_step_and_programs
#print axioms mma_f64_step
#print axioms mma_rows128_step

end Lachesis.Matrix
