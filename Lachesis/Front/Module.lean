import Front.Instr

/-!
# Declarations and a litmus file's header

What the layout (`Front.Layout`) and the launch read of a program, as the reader (`Front.Prog`) builds them from the
text: a variable declaration (`VarDecl`), an entry's directives (`EntryDir`), and a litmus file's header (`LitmusFile`;
the format is `Tools/Runner.lean`'s). A variable is named by its index into the declared names (a litmus file's
`varNames`).
-/

namespace Lachesis.PTX

/-! ## Declarations and entry directives -/

/-- A variable's linkage for placement (S:49816–49951). `.weak` and `.visible` share the first group in `buildLayout`. -/
inductive Linkage
  | none | exported | extern
  deriving DecidableEq, Repr, Inhabited

/-- A variable's shape: a scalar, or an array with its extents, `none` for an omitted one `[]` (S:4133–4155). -/
inductive VarShape
  | scalar
  | array (dims : List (Option Nat))
  deriving DecidableEq, Repr, Inhabited

/-- A variable's initializer (S:4160–4199): none, a scalar `= v`, or a braced list `= {v0, ...}`. -/
inductive VarInit
  | none
  | scalar (v : Int)
  | array (vs : List Int)
  deriving DecidableEq, Repr, Inhabited

/-- One variable of a `.global`, `.shared`, `.local` or `.param` declaration: its id, shape and initializer. -/
structure VarDeclItem where
  varId : Nat
  shape : VarShape := .scalar
  init : VarInit := .none
  deriving DecidableEq, Repr

/-- A variable declaration, or an `.entry` parameter's (S:2808–3321, S:4113–4270). -/
structure VarDecl where
  linkage : Linkage := .none
  space : Space
  align : Option Nat := none
  /-- Its vector arity: 2 or 4 for `.v2` or `.v4`, else 1 (S:4113–4132). -/
  vec : Nat := 1
  ty : Ty
  items : List VarDeclItem
  deriving DecidableEq, Repr

/-- An `.entry`'s performance-tuning and cluster directives (S:49037–49349, S:49952–50070). `.maxntid`, `.reqntid`
and `.reqnctapercluster` take a 1-D, 2-D or 3-D extent, kept as `(x, y, z)` with each omitted component 1, so its total
is the product of the components given (S:49040–49043, S:49083–49085, S:49982–49984). -/
inductive EntryDir
  | maxntid (e : Nat × Nat × Nat)
  | reqntid (e : Nat × Nat × Nat)
  | reqnctapercluster (e : Nat × Nat × Nat)
  | explicitcluster
  | maxclusterrank (n : Nat)
  | minnctapersm (n : Nat)
  | maxnreg (n : Nat)
  deriving DecidableEq, Repr, BEq

/-! ## A litmus file -/

/-- A litmus file's `thread CTA TID` line. The thread's body is read separately (`Front.readLitmus`). -/
structure LitmusThread where
  cta : Nat
  tid : Nat
  deriving BEq, Repr

/-- A litmus file's tensor map line,
`tensormap VAR = TENSOR .type dims {..} strides {..} box {..} steps {..} [im2col lower {..} upper {..} pixels N]
swizzle none|32|64|128 [atom 32|64]` (`Tools/Runner.lean`). The launch places the map at the `.param` variable `varId`
(`Env.tmap`), whose first 128 bytes are its bits (`mapBits`), over the `.global` variable `tensor`. It holds the element
type, the sizes, the strides from axis 1 in bytes, the box and traversal strides (`Axis`), an im2col map's lower and
upper corners and pixels per column (`Im2col`), the swizzle's span (16 for none) and its atom (16 where the line gives
none). -/
structure TmapDecl where
  varId : Nat
  tensor : Nat
  ty : Ty
  dims : List Nat
  strides : List Nat
  box : List Nat
  steps : List Nat
  im2col : Option (List Int × List Int × Nat) := none
  span : Nat
  atom : Nat
  deriving DecidableEq, Repr

/-- A litmus file's header (`Front.readHeader`). It holds the variables' names, which variable ids index; the launch,
`grid` and `cluster` in `x`, `y` and `z` and `block` in `x`, the last line of each kind winning
(`LitmusFile.buildLaunch`); the architecture (`arch`; a second `arch` line is refused); the variables in `varNames`
order, each flagged `true` if a `local` line declares it and `false` if a `decl` line does; and the entry directives,
threads and tensor maps, each in file order. The outcome a test asks about and its expectations belong to the checker
(`Runner.testOf`). -/
structure LitmusFile where
  varNames : Array String
  grid : Nat × Nat × Nat := (1, 1, 1)
  block : Nat := 1
  cluster : Nat × Nat × Nat := (1, 1, 1)
  arch : Option Nat := none
  vars : List (Bool × VarDecl) := []
  dirs : List EntryDir := []
  threads : List LitmusThread := []
  tmaps : List TmapDecl := []
  deriving Repr

end Lachesis.PTX
