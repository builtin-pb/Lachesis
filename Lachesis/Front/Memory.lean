import Front.Kit
import Model.Prog

/-!
# Memory, ordering and warp collectives

The table's entries for loads, stores and atomics, fences and barriers, mbarriers, and the warp-wide collectives. Each
entry cites its instruction's syntax block and reads the qualifiers it spells and its operands in their order.
-/

namespace Lachesis.Front

/-! ## Memory -/

/-- `ld`'s and `st`'s types (S:17798–17806, S:18322–18328). -/
def memTys : List String :=
  ["b8", "b16", "b32", "b64", "b128", "u8", "u16", "u32", "u64", "s8", "s16", "s32", "s64", "f32", "f64"]

/-- A state space's window (S:3279–3292, S:17793): `.shared` is `.shared::cta` (S:17811, S:18338); `.const` is not
read. -/
def spaceWins : List (String × Win) :=
  [("global", .sp .global), ("shared", .sp .shared), ("shared::cta", .sp .shared), ("shared::cluster", .cluster),
   ("local", .sp .local)]

/-- The strength of an `ld` or `st` (S:17779–17787, S:18303–18310): weak for no `.sem` or `.weak`, `.relaxed.sys` for
`.volatile` (S:6983–6985), and `.relaxed` or the instruction's own order (`strong`), each with its scope. -/
def strengthOf {O : Type} (relaxed : O) (strong : String × O) (sem : Option String) (sc : Option Scope) : R (Strength O) :=
  match sem, sc with
  | none, none | some "weak", none => pure .weak
  | some "volatile", none => pure (.strong relaxed .sys)
  | some s, some sc => match [("relaxed", relaxed), strong].lookup s with
    | some o => pure (.strong o sc)
    | none => throw "a scope without a strong .sem"
  | _, _ => throw "a strong .sem without a scope, or a scope without one"

/-- A vector's arity (`.v2`, `.v4`, `.v8`; S:17802, S:18098, S:18322). -/
def arity : R Nat := do pure ((← one [("v2", 2), ("v4", 4), ("v8", 8)]).getD 1)

/-- The window of an access. A 256-bit access, `.v8` of a 32-bit type or `.v4` of a 64-bit one, is in `.global`, its
generic addressing pointing to `.global` only (S:17880–17889, S:18120–18128, S:18381–18389). It is ill-formed in
another space (ptxas 13.3: "global state space expected"). Refused by name: a `.v8` of another type, which PTX supports
only for 32-bit types (S:17880–17882, S:18120–18122, S:18381–18383) and ptxas 13.3 rejects for 64-bit ones, yet takes
in `st.global.v8.b16` (and crashes on the load). -/
def wideOf (n : Nat) (t : PTX.Ty) (w : Win) : R Win :=
  if n * t.width == 256 then match w with
    | .generic | .sp .global => pure (.sp .global)
    | _ => refuse "ill-formed: a 256-bit access outside .global (S:17880-17889, S:18120-18128, S:18381-18389)"
  else if n == 8 then refuse ".v8 of a type other than a 32-bit one, which PTX does not support (S:17880-17882, S:18120-18122, S:18381-18383)"
  else pure w

/-- `.level::prefetch_size` (`.L2::64B`, `.L2::128B` or `.L2::256B`), "treated as a performance hint only"
(S:17911–17920, S:18151–18156, S:20914–20922): read with no meaning where the access names `.global` (`w`). Refused by
name elsewhere: it "may only be used with .global state space and with generic addressing where the address points to
.global state space", and is undefined off it (S:17916–17918). -/
def prefetchSize (w : Win) : R Unit := do
  if (← oneOf ["L2::64B", "L2::128B", "L2::256B"]).isSome && w != .sp .global then
    refuse "a prefetch size without .global (generic addressing off .global undefined, S:17916-17918)"

/-- `.level1::eviction_priority` and `.level2::eviction_priority` (S:17781–17797, S:18089–18095, S:18304–18319),
"treated as a performance hint" (S:16961–16963): read with no meaning where the access names `.global` (`w`), as
`.level2`'s only on a 256-bit access (`wide`; S:17893–17898, S:18133–18138, S:18394–18399). Refused by name elsewhere:
it "is supported for .global state space and generic addresses where the address points to .global state space"
(S:16961–16963), and nothing here checks where a generic address points. -/
def evictionPriority (w : Win) (wide : Bool) : R Unit := do
  let l1 ← oneOf ["L1::evict_normal", "L1::evict_unchanged", "L1::evict_first", "L1::evict_last", "L1::no_allocate"]
  let l2 ← oneOf ["L2::evict_normal", "L2::evict_first", "L2::evict_last"]
  if l2.isSome && !wide then throw ".level2::eviction_priority on an access other than a 256-bit one (S:17893-17898)"
  if (l1.isSome || l2.isSome) && w != .sp .global then
    refuse "an eviction priority without .global (supported where the address points to .global, S:16961-16963)"

/-- The qualifiers `ld` and `st` share (S:17779–17801, S:18303–18325), as `atomic` reads those of `atom` and `red`: the
`.sem` with its scope (`strengthOf`: none, `.weak`, `.volatile`, `.relaxed` or the form's own order `own`), the state
space (from `wins`), the vector and the type (from `tys`). A scoped `.sem` takes `.global`, `.shared` or generic
addressing, and `.volatile` also takes `.local` (S:17855–17875, S:18359–18379). Refused by name: a strong or vector
`.b128`, beyond the memory model's 64-bit scalars (S:6857–6858; a weak one is D-B128's, at `ld`). -/
def access {O : Type} (relaxed : O) (own : String × O) (wins : List (String × Win)) (tys : List String := memTys) :
    R (Option String × Strength O × Win × Nat × PTX.Ty) := do
  let semS ← oneOf ["weak", "volatile", "relaxed", own.1]
  let s ← strengthOf relaxed own semS (← one scopes)
  let w := (← one wins).getD .generic
  let n ← arity
  let t ← ty tys
  unless (s matches .weak) || (match w with
    | .generic | .sp .global | .sp .shared | .cluster => true
    | .sp .local => semS == some "volatile"
    | _ => false) do
    throw "a scoped .sem takes only .global, .shared or generic addressing; .volatile also takes .local (S:17855-17875, S:18359-18379)"
  if t.width == 128 && (!(s matches .weak) || n != 1) then
    refuse "a strong or vector .b128 access (beyond the memory model's 64-bit scalars, S:6857–6858)"
  pure (semS, s, w, n, t)

/-- `ld.param{::func}{.vec}.type d, [a]` and `st.param{::func}{.vec}.type [a], b` (S:17818–17826, S:18339) of a call's
frame variable `a` (`frameAt?`: its bytes `bs` from `a`'s offset on, the first aligned to `al`): element `i` is the type's `k` bytes from `i·k`,
lowest first. A load packs them into its register (`packInto`), sign-extending a signed type in a wider one as `ld`
does (S:17946–17949); a store splits its source into them (`Instr.unpack`), a wider source register cut to the type
(S:8053–8067). A predicated one is refused by name (`SURFACE.md`, Refusals by name): PTX forbids predicating one
that passes an argument or reads a return (S:18341, S:17830–17831). An access with `.param::entry`, which "must be a kernel parameter address, otherwise behavior is undefined"
(S:17826–17827), or with a `.sem`, cache operator or hint, is not covered. One whose address PTX does not guarantee
aligned to its whole size is undefined (S:5605–5614), and refused. -/
def frameAccess (load : Bool) (al : Nat) (bs : List Reg) : Form := do
  need "state space" [("param", ()), ("param::func", ())]
  if (← read).guarded then refuse "a predicated ld.param or st.param of a call's .param variable (S:18341, S:17830-17831)"
  let n := (← one [("v2", 2), ("v4", 4)]).getD 1
  let t ← ty memTys
  let k := t.width / 8
  if bs.length < n * k then throw "an access past the end of a .param variable"
  if al % (n * k) != 0 then refuse "a misaligned access of a call's .param variable (undefined, S:5611-5614)"
  let byteAt := fun (i : Nat) => (bs.drop (i * k)).take k
  if load then
    let xs ← vecOf n (← next)
    let rw ← regWidth t xs
    let ds ← xs.mapM (dstOf (.bits rw))
    let _ ← next
    let ext := if t.signed && rw != t.width then ds.map fun d => Instr.alu (.cvt rw t.width true) d [.reg d] else []
    pure (.ins ((ds.zipIdx.flatMap fun (d, i) => packInto 8 d ((byteAt i).map .reg)) ++ ext))
  else
    let _ ← next
    let xs ← vecOf n (← next)
    let rw ← regWidth t xs
    let ss ← xs.mapM (srcOf (t.at rw))
    pure (.ins (ss.zipIdx.map fun (s, i) => .unpack 8 (byteAt i) s))

/-- `ld{.sem.scope}{.ss}{.cop}{.vec}.type d, [a]` (S:17779–17801) and `ld.global{.cop}.nc{.vec}.type d, [a]`
(S:18086–18092): one access of the type's size per element (S:6857–6860). The destination registers have the type's
width or, for an integer or bit-size type, a wider one; a signed value is sign-extended after the load (S:17946–17949,
S:8673–8675). `.nc` is a read the memory model does not order (`Instr.ldNc`), and a cache operator is a hint
(S:16856–16858). A kernel parameter may be addressed with `.param` or `.param::entry` (S:17818–17826). The `.sem`,
space, vector and type are read as `st`'s (`access`), and a prefetch size and an eviction priority are hints
(`prefetchSize`, `evictionPriority`). Refused by name:
a sink element (S:17902–17910), and `ld.const` (S:3009–3010; a module's `.const` variables are laid out nowhere,
`decodeKernelText`).

Departure from PTX (both): D-B128. A wide access is one access: a weak `.b128` one, of 16 bytes, and an `atom`
on a packed or vector type (`atom`), where PTX's scalars stop at 64 bits and its vectors are their elements'. The memory
model's scalars stop at 64 bits (S:6857–6858), leaving a 16-byte access without a reading; the nearest, a vector's, is
two 8-byte halves (S:6859–6861). A weak operation is morally strong only with its own thread's (S:7102–7104), so one
access and two halves decide the same races, and the same values wherever the program does not race. Where it races, one
access forbids taking its halves from two overlapping writes (`co` orders whole writes), which two halves admit. PTX:
S:6857–6861, S:7102–7104, S:27476–27478. Basis: one access is the simpler reading, and a racy program is bad either way,
so no verdict differs. The machines never split an aligned 16-byte access between its halves: on B300, A100 and H200,
strong `.b128` and `v4` global accesses never tore, nor did an 8-byte load overlapping half of one (T011, T035, T059,
T1122). Tests: `litmus/memory/b128-racing-stores-halves-from-two-writers-races` and its vector twin
`v2-u64-racing-stores-halves-from-two-writers-races`: the model judges both bad (a race), forbidding the first's outcome
and admitting the second's. -/
def ld : Form := do
  match ← frameAt? (← getThe Rest).opds[1]? with
  | some (al, bs) => frameAccess true al bs
  | none =>
    refuseQ (· == "const") "ld.const (S:3009-3010)"
    let nc ← flag "nc"
    let (semS, s, w, n, t) ← access Rd.relaxed ("acquire", .acquire) (spaceWins ++ [("param", .sp .param), ("param::entry", .sp .param)])
    prefetchSize w
    evictionPriority w (n * t.width == 256)
    if s matches .weak then  -- only a weak load names one (S:17779-17800; ptxas rejects .acquire with .cg)
      ignore (if nc then ["ca", "cg", "cs"] else ["ca", "cg", "cs", "lu", "cv"])
    if nc && (semS.isSome || w != .sp .global) then throw "ld.nc is ld.global.nc without .sem"
    let xs ← vecOf n (← next)
    if xs.any (· matches .sink) then
      refuse "a load's sink `_` element (its location is not read, S:17902–17910; `Instr.ld` reads each element)"
    let rw ← regWidth t xs
    let ds ← xs.mapM (dstOf (.bits rw))
    let a ← mem w
    let ext := if t.signed && rw != t.width then ds.map fun d => Instr.alu (.cvt rw t.width true) d [.reg d] else []
    let ww ← wideOf n t w
    pure (.ins ((if nc then Instr.ldNc (t.width / 8) ds a else .ld s ww (t.width / 8) ds a) :: ext))

/-- `st.async{.weak}.shared::cluster.mbarrier::complete_tx::bytes{.vec}.type [a], b, [mb]` (S:18546–18555;
`Instr.stAsync`): `st`'s types of 32 bits or more, a vector of 128 bits at most (S:18549–18553, S:18653–18658), from
sources of one width as `st`'s, a weak `.b128` one access of 16 bytes (D-B128, at `ld`). Refused by name: the
`.release` form (S:18556–18563, S:18638–18651), which no kernel examined uses, and the weak form without
`.shared::cluster`, whose two generic addresses (S:18632–18634) are not read, as `redAsync`'s are not. -/
def stAsync : Form := do
  if (← oneOf ["release", "mmio"]).isSome then refuse "st.async's .release form (S:18556-18563, S:18638-18651)"
  let _ ← one [("weak", ())]
  if !(← flag "shared::cluster") then
    refuse "st.async with generic addresses (S:18632-18634)"
  needs ["mbarrier::complete_tx::bytes"]
  let n ← arity
  let t ← ty memTys
  if t.width < 32 || 128 < n * t.width then throw "st.async's types (S:18549-18553, S:18653-18658)"
  let a ← mem .cluster
  let xs ← vecOf n (← next)
  let rw ← regWidth t xs
  let mb ← mem .cluster
  pure (.ins [.stAsync (t.width / 8) a (← xs.mapM (srcOf (t.at rw))) mb])

/-- `st{.sem.scope}{.ss}{.cop}{.vec}.type [a], b` (S:18303–18325): one access of the type's size per element, from
sources of one width (registers or literals, `vecOf`). The `.sem`, space, vector and type are read as `ld`'s
(`access`), and an eviction priority is a hint (`evictionPriority`). An `st.param{::func}` writes a call's frame variable
(`frameAccess`), and `st.async` is its own form (`stAsync`). Refused by name: `st.param` to any other variable, a
kernel parameter included (read-only, S:2921–2928). A weak `.b128` is one access of 16 bytes (D-B128, at `ld`). -/
def st : Form := do
  match ← frameAt? (← getThe Rest).opds[0]? with
  | some (al, bs) => frameAccess false al bs
  | none =>
    refuseQ (· == "bulk") "st.bulk (S:18753-18800)"
    if (← oneOf ["param", "param::func"]).isSome then
      refuse "st.param{::func} to a variable other than a call's .param variable (S:18339-18341, S:2921-2928)"
    let (_, s, w, n, t) ← access Wr.relaxed ("release", .release) spaceWins
    evictionPriority w (n * t.width == 256)
    if s matches .weak then
      ignore ["wb", "cg", "cs", "wt"]  -- a cache operator, a performance hint (S:16856-16858)
    let aO ← next
    let xs ← vecOf n (← next)
    let rw ← regWidth t xs
    let a ← memOf w aO
    pure (.ins [.st s (← wideOf n t w) (t.width / 8) a (← xs.mapM (srcOf (t.at rw)))])

/-- The integer types `atom` reads, each with its operations and their meanings (Table 41, S:27304–27428). `add`,
`and`, `or`, `xor`, `min` and `max` are the register computation on the old value and `b`. -/
def atomInts : List (String × List (String × (Nat → Bool → AtomOp))) :=
  let ar : List (String × (Nat → Bool → AtomOp)) :=
    [("add", fun w _ => .alu (.add w)), ("min", fun w sg => .alu (.min w sg)), ("max", fun w sg => .alu (.max w sg))]
  let bit : List (String × (Nat → Bool → AtomOp)) :=
    [("and", fun w _ => .alu (.and w)), ("or", fun w _ => .alu (.or w)), ("xor", fun w _ => .alu (.xor w)),
     ("exch", fun _ _ => .exch), ("cas", fun _ _ => .cas)]
  [("u32", ar ++ [("inc", fun _ _ => .inc), ("dec", fun _ _ => .dec)]), ("s32", ar), ("u64", ar),
   ("s64", ar.filter (·.1 != "add")), ("b32", bit), ("b64", bit)]

/-- A plain `.f32` atomic add flushes subnormals to sign-preserving zero in global memory and preserves them in
shared memory (S:27503–27505, S:27913–27915; T903). A generic window leaves the space open. The 16-bit formats
require `.noftz` (S:27505–27512), and `.f64` supports subnormals (S:11208–11209). -/
def fltAtomFtz (f : Float.Fmt) (w : Win) : Option Bool :=
  if f = Float.f32 then
    match w with
    | .generic => none
    | .sp .global => some true
    | _ => some false
  else some false

/-- The type and operation that `atom`, `red` and `cp.reduce` read. An integer type takes its operations
(`atomInts`), `exch` and `cas` only where `swaps`, since `red` and `cp.reduce` have neither (S:27683–27685,
S:21455–21457). A float type takes `add`, the exact sum rounded to nearest even on one element (`AluOp.flt`, S:27498,
S:21499; the form applies it to each element of a register), flushing subnormals as `ftz` decides; a format for which
`ftz` decides nothing is refused. `.noftz` is required on 16-bit float elements and refused on `.add.f32` (S:27243,
S:27256; S:27677, S:27688; S:21500–21503; T905, ptxas 13.4). -/
def atomOp (fts : List String) (ftz : Float.Fmt → Option Bool) (swaps : Bool) : R (PTX.Ty × Nat × AtomOp) := do
  let (ts, t) ← tyNamed (atomInts.map (·.1) ++ fts)
  if let .f fmt k := t then
    if fmt.bits == 16 then need "add.noftz (S:27243, S:27677, S:21500)" [("noftz", ())]
    needs ["add"]
    if fmt = Float.f32 then
      refuseQ (· == "noftz")
        "atom/red/cp.reduce .add.noftz.f32 (S:27243, S:27256, S:27677, S:27688, S:21502-21503; T905)"
    let some z := ftz fmt |
      refuse "generic atom/red .add.f32 (state space determines flushing, S:27503-27505, S:27913-27915)"
    return (t, k, .alu (.flt .add fmt 1 .rn z false))
  let some ops := atomInts.lookup ts | throw s!"{ts}: no operations"
  let op ← need "operation" (ops.map fun (s, f) => (s, f t.width t.signed))
  if !swaps && (op == .exch || op == .cas) then
    throw "red and cp.reduce have no exch or cas (S:27683-27685, S:21455-21457)"
  pure (t, 1, op)

/-- `atom`'s and `red`'s vector qualifier (S:27258–27270, S:27690–27702): `.v2` and `.v4` of `.f32`, `.f16x2` or
`.bf16x2`, and `.v8` too of `.f16` or `.bf16`, so 16 bytes at most (S:27429–27462, S:27839–27870), in the global
window (S:27284, S:27712); 1 where none is given. Refused by name: generic addressing, which PTX allows where the
address falls in the global window, as the model's generic window reaches shared memory too. -/
def vector (t : PTX.Ty) (w : Win) : R Nat := do
  let some n ← one [("v2", 2), ("v4", 4), ("v8", 8)] | pure 1
  unless t matches .f .. && t.width ≤ 32 && n * t.width ≤ 128 do
    throw s!"a vector of {n} not given at this type (S:27429-27462, S:27839-27870)"
  if w == .generic then refuse "a vector atom or red by generic address (S:27284, S:27712)"
  if w != .sp .global then throw "a vector atom or red outside .global (S:27284, S:27712)"
  pure n

/-- The qualifiers `atom` and `red` share (S:27240–27299, S:27665–27712): a `.sem` among the form's own (`sems`;
`.relaxed` where none is given), a scope (`sc` where none is given, `.gpu`), and `.global`, `.shared{::cta,::cluster}`
or generic addressing (S:27245, S:27282–27284, S:27679, S:27710–27712); then the type and operation (`atomOp`), and the
vector's length (`vector`). Subnormals flush as `fltAtomFtz` decides, so a generic `.add.f32`, which can reach either
window, is refused (S:27503–27505, S:27913–27915). -/
def atomic (sems : List (String × Rd × Wr)) (fts : List String) (swaps : Bool) (sc : Scope := .gpu) :
    R (Strength (Rd × Wr) × Win × PTX.Ty × Nat × Nat × AtomOp) := do
  let o := (← one sems).getD (.relaxed, .relaxed)
  let s := Strength.strong o ((← one scopes).getD sc)
  let w := (← one (spaceWins.filter (·.1 != "local"))).getD .generic
  let (t, k, op) ← atomOp fts (fltAtomFtz · w) swaps
  pure (s, w, t, ← vector t w, k, op)

/-- A vector's sources `xs` of type `t` as one source, the first lowest (`packInto`; S:27287–27288, S:27715–27716), or
the one source itself. -/
def packedSrc (t : PTX.Ty) (xs : List Opd) : R (List (Instr Reg) × Src Reg) := do
  match ← xs.mapM (srcOf t) with
  | [x] => pure ([], x)
  | xs => do let r ← freshReg; pure (packInto t.width r xs, .reg r)

/-- `atom{.sem}{.scope}{.space}.op.type d, [a], b{, c}` (S:27240–27299; `atomic`), `c` only with `.cas`. On a packed
or vector type (S:27258–27270), one access of all its `e` elements, each updated by the operation (`AluOp.flt` on `e`
elements), from `b`'s registers packed (`packedSrc`) into `d`'s, unpacked (`Instr.unpack`; S:27287–27288).

The `atom` is one atomic access (D-B128, at `ld`), where "the atomicity is guaranteed separately for each of the
individual scalar elements; the entire atom is not guaranteed to be atomic as a single access" (S:27476–27478). Looser:
two such `atom`s take one order in all their elements. Stricter: an access of one element alone overlaps the `atom`
partly, so it races where unordered (`Tests/Ins.lean`, `vector_red_race`). Shortcut: no production or proved kernel runs
one, so no verdict changes, and no machine split one: two contributors' racing `.v4.f32` adds took one order in all four
elements in 56,832,000 pairs on the B300 and 50,688,000 on the H200, as did `red.v4` (T1207). `red` keeps PTX's elements
(`Instr.red`): the model has no access returning several elements each atomic alone, and one access is what the machines
did. -/
def atom : Form := do
  let (s, w, t, n, k, op) ← atomic [("relaxed", (.relaxed, .relaxed)), ("acquire", (.acquire, .relaxed)),
    ("release", (.relaxed, .release)), ("acq_rel", (.acquire, .release))] ["f32", "f64", "f16", "bf16", "f16x2", "bf16x2"]
    true
  let dO ← next
  let a ← mem w
  if n * k == 1 then
    let d ← dstOf t.kind dO
    let b ← src t
    let c ← if op == .cas then do pure [← src t] else pure []
    pure (.ins [.atom s w (t.width / 8) op d a (b :: c)])
  else
    -- a packed or vector type is a floating-point one (`atomOp`, `vector`)
    let .alu (.flt o f _ m z sat) := op | throw "a packed or vector atom of a floating-point operation only"
    let ds ← (← vecOf n dO).mapM (dstOf (.bits t.width))
    let (pre, b) ← packedSrc t (← vecOf n (← next))
    let r ← if let [d] := ds then pure d else freshReg
    pure (.ins (pre ++ .atom s w (n * t.width / 8) (.alu (.flt o f (n * k) m z sat)) r a [b] ::
      if n == 1 then [] else [.unpack t.width ds (.reg r)]))

/-! ## Fences and barriers -/

/-- The restricted fences' forms (S:26983–26998, S:27052–27060), thread fences or, with `proxy`, uni-directional proxy
fences: `.sync_restrict::shared::cta` with `.release`, and `.sync_restrict::shared::cluster` with `.acquire`, each at
`.cluster`; `none` for neither. `.sync_restrict::shared::cluster::read`, a non-cumulative release (S:27062–27068), is
refused by name (`SURFACE.md`, Refusals by name). A restricted acquire acquires the operations on `.shared::cluster`
objects that its synchronization carries (D-RACQ, at `Model.lean`'s `Restricts`). -/
def restrictedFence (proxy : Bool) : R (Option Restrict) := do
  refuseQ (· == "sync_restrict::shared::cluster::read")
    "fence.proxy.async::generic.release.sync_restrict::shared::cluster::read (S:26998, S:27062-27068)"
  if ← flag "sync_restrict::shared::cta" then
    need "semantics" [("release", ())]
    need "scope" [("cluster", ())]
    return some (.sharedCta proxy)
  if ← flag "sync_restrict::shared::cluster" then
    need "semantics" [("acquire", ())]
    need "scope" [("cluster", ())]
    return some (.sharedCluster proxy)
  return none

/-- `fence{.sem}.scope` (S:26980–27013; `.acq_rel` where none is given, S:27038–27039), and the restricted fences
`fence.mbarrier_init.release.cluster` (S:26988–26991) and `fence.{release,acquire}.sync_restrict` (`restrictedFence`):
`Fence.thread`, `Fence.restricted`. -/
def fence : Form := do
  if let some c ← restrictedFence false then
    return .ins [.fence (.restricted c)]
  if ← flag "mbarrier_init" then
    needs ["release", "cluster"]
    return .ins [.fence (.restricted .mbarInit)]
  let o := (← one [("sc", FOrd.sc), ("acq_rel", .acqRel), ("acquire", .acquire), ("release", .release)]).getD .acqRel
  pure (.ins [.fence (.thread o (← need "scope" scopes))])

/-- The windows a bulk copy names (S:21101–21210: `.dst`, `.src`) and an async proxy fence (S:26980–27013). -/
def bulkWins : List (String × Win) := [("global", .sp .global), ("shared::cta", .sp .shared), ("shared::cluster", .cluster)]

/-- `fence.proxy.async{.global|.shared::cta|.shared::cluster}` (S:26980–27013, S:27095–27125), and its synonym
`membar.proxy` (S:27108): the async proxy fence of the window named, or of all memory where none is. The bidirectional
`fence.proxy.alias` orders only "memory accesses performed using virtually aliased addresses to the same memory
location" (S:27098–27099, S:7050–7053) and acts within its thread (S:27089–27093): `Fence.aliased`, which orders where
the host maps a memory at two addresses (`Exec.Across`) and in one launch, whose bytes each have one, nothing: a line
only in a launch read with others (`Names.dependent`). Refused by name: `.alias` with a `.sem`, which "can form a
release sequence" (S:27104–27105), and the fabric forms (S:27000). The uni-directional `fence.proxy.async::generic`
comes only restricted (S:26996–26998, `restrictedFence`). -/
def fenceProxy : Form := do
  if ← flag "async::generic" then
    let some c ← restrictedFence true | refuse "fence.proxy.async::generic without .sync_restrict (S:26996-26998)"
    return .ins [.fence (.restricted c)]
  if ← flag "alias" then
    refuseQ (fun q => ["acquire", "release"].contains q || (q.splitOn "::").contains "fabric")
      "fence.proxy.alias with .acquire or .release, and the fabric forms (S:27000, S:27104-27105)"
    return .ins (if (← read).dependent then [.fence .aliased] else [])
  if !(← flag "async") then refuse "a proxy fence other than fence.proxy.async and .alias (S:26990-27014)"
  let w := (← one bulkWins).getD .generic
  pure (.ins [.fence (.proxy w)])

/-- `membar.{cta,gl,sys}`: `fence.sc` at scope `.cta`, `.gpu` or `.sys` (S:27074–27076, S:6799–6800). -/
def membar : Form := do
  pure (.ins [.fence (.thread .sc (← need "level" [("cta", Scope.cta), ("gl", .gpu), ("sys", .sys)]))])

/-- `barrier{.cta}.sync{.aligned} a{, b}`, `barrier{.cta}.arrive{.aligned} a, b`,
`barrier{.cta}.red.popc{.aligned}.u32 d, a{, b}, {!}c`, `barrier{.cta}.red.op{.aligned}.pred p, a{, b}, {!}c`, and their
`bar{.cta}` spellings (S:26668–26681; `bar` is `barrier.aligned`, S:26755–26757): `Instr.bar` on `.u32` operands, an
omitted count read as 0 (`Env.barCount`), the reduction's operation as `BarForm.red` gives it (S:26729–26732). An
immediate id or count that no step takes is refused, as ptxas rejects it (S:26691–26696). `.aligned` is dropped: every
warp meeting is at one line (D-WARP). -/
def barrier (named : Bool) : Form := do
  ignore ["cta"]  -- `barrier.cta` is `barrier`, the CTA its only scope (S:26668-26677)
  if !named then ignore ["aligned"]
  let red ← if ← flag "red" then do
      let (o, tn, t) ← need "reduction" [("popc", (AluOp.add 32, "u32", PTX.Ty.u 32)), ("and", (.and 1, "pred", .pred)),
        ("or", (.or 1, "pred", .pred))]
      need "type" [(tn, ())]
      pure (some (o, ← dst t))
    else pure none
  let wait ← if red.isSome then pure true else need "sync or arrive" [("sync", true), ("arrive", false)]
  let b ← src (.u 32)
  let n ← if wait && (← getThe Rest).opds.length == (if red.isSome then 1 else 0) then pure (.imm 0) else src (.u 32)
  let f ← match red with
    | some (o, d) => do let (c, neg) ← predSrc; pure (BarForm.red o d c neg)
    | none => pure (if wait then .sync else .arrive)
  let s : TState Reg := { regs := fun _ => none }
  let idOk := match b with | .imm _ => (s.barId noLaunch b).isSome | _ => true
  let nOk := match n with | .imm v => (noLaunch.barCount v wait).isSome | _ => true
  if !(idOk && nOk) then
    refuse "a CTA barrier's immediate id or thread count no step takes (S:26691–26696; ptxas rejects it)"
  pure (.ins [.bar b n f])

/-- `bar.warp.sync membermask` (S:26846–26863), its membermask read by `maskOpd`; a partial literal is refused by name
(D-WARP). -/
def barWarp : Form := do
  let m ← maskOpd (← next)
  if m matches .imm n then if m != .imm full then refuse "bar.warp.sync on a partial membermask (D-WARP)"
  pure (.ins [.barWarp m])

/-- `barrier.cluster.arrive{.sem}{.aligned}` (`.release` where none is given) and
`barrier.cluster.wait{.acquire}{.aligned}` (S:26896–26942). `.aligned` is dropped: every warp meeting is at one line
(D-WARP; S:26939–26942); `.acquire` is the wait's one semantics, assumed when absent (S:26936–26937). -/
def cluArrive : Form := do
  ignore ["aligned"]
  pure (.ins [.cluArrive ((← one [("release", Wr.release), ("relaxed", .relaxed)]).getD .release)])

def cluWait : Form := do
  ignore ["aligned"]
  ignore ["acquire"]
  pure (.ins [.cluWait])

/-! ## Mbarriers -/

/-- The windows an mbarrier is named in: `.shared{::cta}` (S:29115), and with `.shared::cluster` (`anyShared`,
S:29446). -/
def ctaShared : List (String × Win) := [("shared", .sp .shared), ("shared::cta", .sp .shared)]
def anyShared : List (String × Win) := ctaShared ++ [("shared::cluster", .cluster)]

/-- An mbarrier's `.b64` address `[a]`: its window, the lines computing it and the address. In the window its
qualifier names among `xs`; with none, a generic address (S:29144–29146), converted to an address of the window `g`
PTX's text for the form names, `.shared::cta` (`.sp .shared`) or the cluster's (`.cluster`), by `cvta.to`'s lines
(`cvtaInto`). Where `a` lies outside that window the address is any number, some of which name nothing, and the access
then has no step: "the behavior is undefined" (S:29144–29146). -/
def mbMem (xs : List (String × Win)) (g : Win) : R (Win × List (Instr Reg) × Src Reg) := do
  let w? ← one xs
  needs ["b64"]
  if let some w := w? then return (w, [], ← mem w)
  let a ← mem .generic
  let r ← freshReg
  pure (g, (← cvtaInto true (← windowOf .shared (g != .cluster)) a) r, .reg r)

/-- An mbarrier count: an immediate in its range (`mbCount`), read as written, one outside it being refused, as PTX
bounds it (S:29127–29130, S:29474–29475; ptxas 13.3 rejects it in `init` and a 0 in `arrive`, but takes an `arrive`'s
2^20); or a 32-bit register. -/
def countOf (o : Opd) : R (Src Reg) := do
  match ← natLit? o with
  | some v => if (mbCount v).isSome then pure (.imm v) else
    refuse "an mbarrier count outside [1, 2^20 - 1] (S:29127-29130, S:29474-29475, S:28812-28846)"
  | none => srcOf (.b 32) o

/-- `mbarrier.init{.shared{::cta}}.b64 [a], count` (S:29111–29130) and `mbarrier.inval{.shared{::cta}}.b64 [a]`
(S:29193–29197), a generic address in the `.shared::cta` window (`mbMem`; S:29144–29146, S:29210–29212). -/
def mbInit : Form := do
  let (_, ls, a) ← mbMem ctaShared (.sp .shared)
  pure (.ins (ls ++ [.mbInit a (← countOf (← next))]))

def mbInval : Form := do
  let (_, ls, a) ← mbMem ctaShared (.sp .shared)
  pure (.ins (ls ++ [.mbInval a]))

/-- An mbarrier operation's `.sem.scope`, given together or not at all (S:29954, S:29876): a `.sem` spelled in `sems`,
and the scope `.cta` or `.cluster`. -/
def mbOrder {α : Type} (sems : List (String × α)) : R (Option (α × Scope)) := do
  match ← one sems, ← one [("cta", Scope.cta), ("cluster", .cluster)] with
  | none, none => pure none
  | some s, some c => pure (some (s, c))
  | _, _ => throw ".sem and .scope are given together (S:29954, S:29876)"

/-- `mbarrier.expect_tx{.relaxed.scope}{.space}.b64 [a], tx` and `mbarrier.complete_tx…` (S:29268–29365):
`.relaxed.cta` where none is given, `.relaxed` being the one `.sem` (S:29274, S:29357), a generic address in the
cluster's window, which holds the `.shared::cta` one (`mbMem`; S:29291–29293, S:29378–29380). The multicast forms are
not read. -/
def mbTx (expect : Bool) : Form := do
  let sc := ((← mbOrder [("relaxed", ())]).map (·.2)).getD .cta
  let (w, ls, a) ← mbMem anyShared .cluster
  let tx ← src (.b 32)
  pure (.ins (ls ++ [.mbTx expect sc w a tx]))

/-- `mbarrier.arrive{.expect_tx}{.sem.scope}{.space}.b64 state, [a]{, n}` (S:29435–29452): `.release.cta` where none
is given, and a count of 1 where none is given and with `.expect_tx`, whose operand is the transaction count. On
`.shared::cluster` the state is the sink (S:29441, S:29443). A generic address is in the `.shared::cta` window (`mbMem`;
S:29456–29458). `.noComplete` and the multicast forms are not read. -/
def mbArrive : Form := do
  let expTx ← flag "expect_tx"
  let (o, sc) := (← mbOrder [("release", Wr.release), ("relaxed", .relaxed)]).getD (.release, .cta)
  let dO ← next
  let (w, ls, a) ← mbMem anyShared (.sp .shared)
  if w == .cluster && !(dO matches .sink) then refuse "ill-formed: an arrive on .shared::cluster returns no state (S:29441, S:29443)"
  let d ← dstOf (.bits 64) dO
  let (n, tx) ← match expTx, ← next? with
    | true, some t => do pure (Src.imm 1, ← srcOf (.b 32) t)
    | false, none => pure (.imm 1, .imm 0)
    | false, some o => do pure (← countOf o, .imm 0)
    | true, none => throw "mbarrier.arrive.expect_tx without its transaction count"
  pure (.ins (ls ++ [.arrive (.strong (.relaxed, o) sc) w d a n tx]))

/-- `mbarrier.{test,try}_wait{.parity}{.sem.scope}{.shared{::cta}}.b64 p, [a], phase{, hint}` (S:29846–29880): a
query of the phase, by its parity (`.parity`, 32 bits) or by a state (64 bits), `.acquire.cta` where none is given
(S:29945–29951), a generic address in the `.shared::cta` window (`mbMem`; S:29931–29933). A `try_wait`'s time hint is
an operand it reads. Its meaning is its loop's (`Loop.lean`). -/
def mbWait (isTry : Bool) : Form := do
  let par ← flag "parity"
  let (o, sc) := (← mbOrder [("acquire", Rd.acquire), ("relaxed", .relaxed)]).getD (.acquire, .cta)
  let .word p ← next | throw "waitComplete is a predicate register"
  let (d, _) ← regNamed (· == .pred) p
  let (_, ls, a) ← mbMem ctaShared (.sp .shared)
  let (ph, x) ← if par then do pure (Phase.parity, ← src (.b 32)) else do pure (Phase.token, ← src (.b 64))
  let hint ← if isTry then (← next?).mapM (srcOf (.b 32)) else pure none
  pure (.query ls o sc d a ph x hint)

/-! ## Memory and collectives -/

/-- `red.async`'s operations and the types its syntax gives each (S:28052–28097): the mbarrier form's (`mb`), or the
`.release` form's `.add`. -/
def redAsyncOps (mb : Bool) : List (String × List String) :=
  if mb then [("inc", ["u32"]), ("dec", ["u32"]), ("min", ["u32", "s32"]), ("max", ["u32", "s32"]), ("and", ["b32"]),
    ("or", ["b32"]), ("xor", ["b32"]), ("add", ["u32", "s32", "u64"])]
  else [("add", ["u32", "s32", "u64", "s64"])]

/-- `red.async` (S:28044–28212; `Instr.redAsync`). The `.release` form `red.async.release.scope{.global}.add.type [a], b`
(S:28091–28097, S:28181–28193), its scope `.gpu` or `.sys` read as `red`'s is (`scopes`), its address in the global
window with or without `.global`; and the `.relaxed.cluster{.shared::cluster}{.mbarrier::complete_tx::bytes}` form
`[a], b, [mb]` (S:28052–28089, S:28152–28178), its completion mechanism the default where none is given
(S:28177–28179). Each operation is the one `atom` and `red` read under its name (`atomInts`), on the types the form's
syntax gives it (`redAsyncOps`). Refused by name: `.mmio` (S:28117, S:28186), whose operations the model does not cover
(S:6961–6978), and the mbarrier form without `.shared::cluster`, whose two generic addresses (S:28173–28175) are not
read. -/
def redAsync : Form := do
  refuseQ (· == "mmio") "red.async.mmio (S:28117, S:28186; .mmio operations are not covered, S:6961-6978)"
  let rel ← flag "release"
  let s : Strength (Rd × Wr) ← if rel then do
      let _ ← one [("global", ())]
      pure (.strong (.relaxed, .release) (← need "scope" (scopes.filter (["gpu", "sys"].contains ·.1))))
    else do
      needs ["relaxed", "cluster"]
      let _ ← one [("mbarrier::complete_tx::bytes", ())]
      if !(← flag "shared::cluster") then
        refuse "red.async's mbarrier form with generic addresses (S:28173-28175)"
      pure (.strong (.relaxed, .relaxed) .cluster)
  let (ts, f) ← need "operation" ((redAsyncOps !rel).filterMap fun (o, ts) =>
    ((atomInts.flatMap (·.2)).lookup o).map (o, ts, ·))
  let t ← ty ts
  let a ← mem (if rel then .sp .global else .cluster)
  let b ← src t
  let mb ← if rel then pure none else do pure (some (← mem .cluster))
  pure (.ins [.redAsync s (t.width / 8) (f t.width t.signed) a b mb])

/-- `red{.sem}{.scope}{.space}.op{.noftz}{.vec}.type [a], b` (S:27665–28040; `atomic`), without `.exch` or `.cas`
(S:27683–27685), operating element by element for a packed or vector type (S:27886–27888), a vector's sources packed
into one (`packedSrc`). -/
def red : Form := do
  let (s, w, t, n, k, op) ← atomic [("relaxed", (.relaxed, .relaxed)), ("release", (.relaxed, .release))]
    ["f32", "f64", "f16", "bf16", "f16x2", "bf16x2"] false
  let a ← mem w
  let (pre, b) ← packedSrc t (← vecOf n (← next))
  pure (.ins (pre ++ [.red s w (t.width / 8 / k) (n * k) op a [b]]))

/-- A `multimem` instruction's types (S:18832, S:18853); not covered, `.e4m3` and `.e5m2`. -/
def multiTys : List String := atomInts.map (·.1) ++ ["f16", "f16x2", "bf16", "bf16x2", "f32", "f64"]

/-- A `multimem` instruction at `a` on `n` registers of type `t`, all their elements in one register (`packedSrc`,
`Instr.unpack`), each of a packed type's its own. An address with no state space must fall in `.global` (S:18882–18884),
where alone a multimem address lies (`Env.multi`). -/
def multimem (t : PTX.Ty) (n : Nat) (a : Src Reg) (op : MultiOp Reg) : Instr Reg :=
  let e := t.shape.elim 1 (·.2)
  .multimem (t.width / 8 / e) (n * e) a op

/-- `multimem.st{.sem.scope}{.global}{.vec}.type [a], b` (S:18821–18822, S:18839–18840), its qualifiers `st`'s
(`access`), weak where no `.sem` is given (S:18972–18974). -/
def multiSt : Form := do
  let (_, s, _, n, t) ← access Wr.relaxed ("release", .release) [("global", .sp .global)] multiTys
  let a ← mem (.sp .global)
  let (pre, x) ← packedSrc t (← vecOf n (← next))
  pure (.ins (pre ++ [multimem t n a (.st s x)]))

/-- `multimem.red{.sem}{.scope}{.global}.op.type [a], b` (S:18824), its qualifiers and operations `red`'s (`atomic`) but
for the default scope, `.sys` (S:18978–18979). Refused by name: a floating-point type, for which PTX names no rounding and
no flush, as it does for `red`. -/
def multiRed : Form := do
  refuseQ (fun q => (PTX.types.lookup q).any (· matches .f ..)) "multimem.red of a floating-point type (no rounding stated, S:18842, S:18854)"
  match ← atomic [("relaxed", .relaxed, .relaxed), ("release", .relaxed, .release)] [] false .sys with
  | (s, .generic, t, _, _, .alu o) | (s, .sp .global, t, _, _, .alu o) => pure (.ins [multimem t 1 (← mem (.sp .global)) (.red s o (← src t))])
  | _ => uncovered

/-- `multimem.ld_reduce{.sem.scope}{.global}.op{.acc::f32}{.vec}.type d, [a]` (S:18818–18819, S:18836–18837), its
qualifiers `ld`'s (`access`), weak where no `.sem` is given (S:18972–18974). The reduction of floating-point numbers is
their sum, accumulated in their type's format or `.f32` (S:18943–18960). Refused by name: their `.min` and `.max`. -/
def ldReduce : Form := do
  let (_, s, _, n, t) ← access Rd.relaxed ("acquire", .acquire) [("global", .sp .global)] multiTys
  let o ← match t with
    | .f f _ => do
      refuseQ (["min", "max"].contains ·) "multimem.ld_reduce.min or .max of a floating-point type (its NaNs not stated, S:18849)"
      needs ["add"]
      pure (.sum f ((← one [("acc::f32", Float.f32)]).getD f))
    | _ => match (← need "operation" ((atomInts.filter (PTX.types.lookup ·.1 == some t)).flatMap (·.2))) t.width t.signed with | .alu o => pure (.int o) | _ => uncovered
  let (ds, r) := (← (← vecOf n (← next)).mapM (dstOf t.kind), ← freshReg)
  pure (.ins [multimem t n (← mem (.sp .global)) (.ldReduce s o r), .unpack t.width ds (.reg r)])

/-- `shfl.sync.mode.b32 d{|p}, a, b, c, membermask` (S:17316–17390), with a fresh `p` where none is given. -/
def shfl : Form := do
  needs ["sync"]
  let md ← need "mode" [("up", ShflMode.up), ("down", .down), ("bfly", .bfly), ("idx", .idx)]
  needs ["b32"]
  let (d, p) ← match ← next with
    | .pipe a b => do pure (← dstOf (.bits 32) a, ← dstOf .pred b)
    | o => do pure (← dstOf (.bits 32) o, ← freshReg)
  let a ← src (.b 32)
  let b ← src (.b 32)
  let c ← src (.b 32)
  pure (.ins [.shfl md d p a b c (← maskOpd (← next))])

/-- `vote.sync.{all,any,uni}.pred d, {!}a, membermask` and `vote.sync.ballot.b32 d, {!}a, membermask` (S:28372–28419),
`a` a predicate register. -/
def vote : Form := do
  needs ["sync"]
  let md ← need "mode" [("all", VoteMode.all), ("any", .any), ("uni", .uni), ("ballot", .ballot)]
  let t ← if md == .ballot then do needs ["b32"]; pure (PTX.Ty.b 32) else do needs ["pred"]; pure .pred
  let d ← dst t
  let (a, neg) ← predSrc
  pure (.ins [.vote md d a neg (← maskOpd (← next))])

/-- `elect.sync d|p, membermask` (S:28672–28692). -/
def elect : Form := do
  needs ["sync"]
  let .pipe a b ← next | throw "elect.sync d|p"
  let d ← dstOf (.bits 32) a
  let p ← dstOf .pred b
  pure (.ins [.elect d p (← maskOpd (← next))])

/-- `redux.sync.op.type d, a, membermask` (S:28536–28573): PTX's table of operations and types (S:28547–28555), each a
register computation at 32 bits, signed for `.s32` (S:28566–28573), with its identity (`Instr.redux`); `.min` and `.max`
`{.abs}{.NaN}.f32` the `.f32` pick (`Float.Arith.pick`: +0 above −0, S:28575; `.NaN` absorbing, S:28580–28581, else a
NaN giving way, S:28583–28584), with `.abs` of each source's absolute value (S:28577–28578), taken into a fresh register
first (`AluOp.flt`). The pick's identity is a NaN, which gives way to every number, and under `.NaN` the infinity no
number passes (−∞ for `.max`, +∞ for `.min`). The canonical NaN PTX gives an all-NaN reduction, or under `.NaN` one
meeting a NaN (S:28580–28584), is `reduxOf`'s, whose fold takes every offer through `AluOp.apply`. -/
def redux : Form := do
  needs ["sync"]
  let opS ← need "operation" (["add", "min", "max", "and", "or", "xor"].map fun s => (s, s))
  let (ts, t) ← tyNamed ["u32", "s32", "b32", "f32"]
  if let .f f _ := t then
    let hi ← match opS with
      | "min" => pure false | "max" => pure true
      | _ => throw s!"redux.sync.{opS}.f32, no PTX combination (S:28554-28555)"
    let abs ← flag "abs"
    let nan ← flag "NaN"
    let o := AluOp.flt (.pick hi nan 2) f 1 .rn false false
    let e := if nan then (f.inf hi).getD f.canon else f.canon
    let d ← dst t
    let a ← src t
    let m ← maskOpd (← next)
    if !abs then return .ins [.redux o e d a m]
    let r ← freshReg
    return .ins [.alu (.flt .abs f 1 .rn false false) r [a], .redux o e d (.reg r) m]
  let (o, e) ← match opS, ts with
    | "add", "u32" | "add", "s32" => pure (AluOp.add 32, 0)
    | "min", "u32" => pure (.min 32 false, 2 ^ 32 - 1) | "min", "s32" => pure (.min 32 true, 2 ^ 31 - 1)
    | "max", "u32" => pure (.max 32 false, 0) | "max", "s32" => pure (.max 32 true, 2 ^ 31)
    | "and", "b32" => pure (.and 32, 2 ^ 32 - 1) | "or", "b32" => pure (.or 32, 0) | "xor", "b32" => pure (.xor 32, 0)
    | _, _ => throw s!"redux.sync.{opS}.{ts}, no PTX combination (S:28547–28552)"
  let d ← dst t
  let a ← src t
  pure (.ins [.redux o e d a (← maskOpd (← next))])

/-- `createpolicy.fractional.level::primary_priority{.level::secondary_priority}.b64 d{, fraction}` (S:19336–19460):
`Instr.createPolicy`, the priorities read and dropped (S:19359–19362), the fraction a `.f32` source, 1.0 when not given
(S:19425–19426). `createpolicy.range{.global}`, `.range.fabric` and `.cvt` are refused by name (`SURFACE.md`,
Refusals by name). -/
def createPolicy : Form := do
  refuseQ (fun q => q == "range" || q == "cvt") "createpolicy.range and createpolicy.cvt (S:19345-19357)"
  needs ["fractional"]
  let _ ← need "primary priority" [("L2::evict_last", ()), ("L2::evict_normal", ()), ("L2::evict_first", ()),
    ("L2::evict_unchanged", ())]
  ignore ["L2::evict_first", "L2::evict_unchanged"]  -- the secondary priority, a hint (S:19359-19362, S:17929-17930)
  needs ["b64"]
  let d ← dst (.b 64)
  let fraction ← match ← next? with
    | some o => srcOf (.f Float.f32 1) o
    | none => pure (.imm 0x3F800000)
  pure (.ins [.createPolicy d fraction])

/-- `activemask.b32 d` (S:28512–28524). -/
def activemask : Form := do needs ["b32"]; pure (.ins [.activemask (← dst (.b 32))])

/-- `mapa{.shared::cluster}.{u32,u64} d, a, b` (S:20520–20553): `Instr.mapa`. Without `.shared::cluster`, `a` and `d`
are "generic addresses pointing to shared memory", `d` the one "in CTA b corresponding to" `a` (S:20543–20549): `a`'s
`.shared::cluster` address (`cvta.to.shared::cluster`'s lines, `cvtaInto`), mapped, and back to its generic address
(`cvta.shared::cluster`'s). An `a` outside the cluster's shared window converts to any number, most of which `mapa` maps
to none (`mapaOf`), and the statement then has no step. Refused by name: a generic `.u32`, as a generic address has the
module's address size, 64 (S:48416–48426). -/
def mapa : Form := do
  let cl ← flag "shared::cluster"
  let t ← ty ["u32", "u64"]
  let d ← dst t
  let a ← src t
  let b ← src (.u 32)
  if cl then return .ins [.mapa d a b]
  if t.width != 64 then refuse "a generic mapa.u32 (the module's address size is 64, S:48416-48426)"
  let (s, m) := (← freshReg, ← freshReg)
  pure (.ins ((← cvtaInto true (← windowOf .shared false) a) s ++ .mapa m (.reg s) b ::
    (← cvtaInto false (← windowOf .shared false) (.reg m)) d))
end Lachesis.Front
