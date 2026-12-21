import Model.Syntax

/-!
# PTX's types and special registers

The types that instructions and declarations name (`Ty`), the kind of register each fits (`Kind`), and the special
registers a launch fixes (`SReg`; `Front.launched` lists them). The readers look a type up by its spelling in `types`
(Table 8, S:3371–3405; the alternate formats and packed types, S:3431–3657).
-/

namespace Lachesis.PTX

/-- A register's kind (S:2979–2999): a predicate, or `w` bits. -/
inductive Kind | pred | bits (w : Nat)
  deriving DecidableEq, Repr

/-- A type (Table 8, S:3371–3405): `w` bits untyped, unsigned or signed; `n` elements of a floating-point format, more
than one for a packed type (S:3537–3657); or the predicate. -/
inductive Ty | b (w : Nat) | u (w : Nat) | s (w : Nat) | f (fmt : Float.Fmt) (n : Nat) | pred
  deriving DecidableEq, Repr

def Ty.width : Ty → Nat
  | .b w | .u w | .s w => w
  | .f fm n => fm.bits * n
  | .pred => 1

def Ty.kind (t : Ty) : Kind := if t matches .pred then .pred else .bits t.width

/-- An integer or bit-size type (S:3376–3392). -/
def Ty.int (t : Ty) : Bool := t matches .b _ | .u _ | .s _

def Ty.signed (t : Ty) : Bool := t matches .s _

/-- An integer or bit-size type `t` at `rw` bits, its signedness kept; other types unchanged. It types, for example, a
literal at the width of the register it meets (`Src.imm`, S:2409–2412). -/
def Ty.at (t : Ty) (rw : Nat) : Ty := match t with | .u _ => .u rw | .s _ => .s rw | .b _ => .b rw | t => t

/-- A floating-point type's element format and elements per register. -/
def Ty.shape : Ty → Option (Float.Fmt × Nat)
  | .f fm n => some (fm, n)
  | _ => none

/-- The types a declaration may name, with their spellings (Table 8, S:3371–3405). -/
def declTypes : List (String × Ty) :=
  [("b8", .b 8), ("b16", .b 16), ("b32", .b 32), ("b64", .b 64), ("b128", .b 128),
   ("u8", .u 8), ("u16", .u 16), ("u32", .u 32), ("u64", .u 64),
   ("s8", .s 8), ("s16", .s 16), ("s32", .s 32), ("s64", .s 64),
   ("f16", .f Float.f16 1), ("f32", .f Float.f32 1), ("f64", .f Float.f64 1),
   ("f16x2", .f Float.f16 2), ("pred", .pred)]

/-- The type qualifiers: a declaration's (`declTypes`), and those only an instruction names, the additional packed and
alternate formats (S:3431–3510, S:3537–3657) with `cvt.rs`'s fours `.e4m3x4`, `.e5m2x4`, `.e2m1x4`, `.e2m3x4` and
`.e3m2x4` (S:19683–19685). In particular `.bf16` and `.bf16x2` call for bit-size variables (S:3441–3444,
S:3539–3544). `.ue8m0x2` is no `Ty`. Its format has no `Float.Fmt` (`Float.ue8m0`) and `cvt` reads it by name. -/
def types : List (String × Ty) :=
  declTypes ++ [("bf16", .f Float.bf16 1), ("bf16x2", .f Float.bf16 2), ("f32x2", .f Float.f32 2),
    ("tf32", .f Float.tf32 1)] ++ [("e4m3", Float.e4m3), ("e5m2", Float.e5m2), ("e2m1", Float.e2m1),
    ("e2m3", Float.e2m3), ("e3m2", Float.e3m2)].flatMap fun (s, f) => [(s ++ "x2", .f f 2), (s ++ "x4", .f f 4)]

/-- A vector special register's dimension: `.x`, `.y` or `.z` (S:46588–46840). -/
inductive Dim3
  | x | y | z
  deriving DecidableEq, Repr, Inhabited

/-- A lane mask's comparison: `%lanemask_le` or `%lanemask_ge`, the two the front end reads (S:47271–47410). -/
inductive LaneMaskCmp
  | le | ge
  deriving DecidableEq, Repr, Inhabited

/-- The special registers a launch fixes: "predefined, read-only" registers "initialized with" the thread's place, the
launch's shape (S:46588–47410), or the grid's "temporal grid identifier" (`%gridid`, S:46978–46986). Those the front
end reads that a launch does not fix are in `Front.varying`. -/
inductive SReg
  | tid (d : Dim3) | ntid (d : Dim3) | laneid | ctaid (d : Dim3) | nctaid (d : Dim3)
  | clusterid (d : Dim3) | nclusterid (d : Dim3) | clusterCtaid (d : Dim3) | clusterNctaid (d : Dim3) | clusterCtarank
  | clusterNctarank | lanemask (c : LaneMaskCmp) | gridid
  deriving DecidableEq, Repr

/-! ## Spellings -/

def Dim3.print : Dim3 → String
  | .x => "x" | .y => "y" | .z => "z"

/-- A special register as PTX spells it (Table 3, S:2314–2393). -/
def SReg.print : SReg → String
  | .tid d => s!"%tid.{d.print}" | .ntid d => s!"%ntid.{d.print}" | .laneid => "%laneid"
  | .ctaid d => s!"%ctaid.{d.print}" | .nctaid d => s!"%nctaid.{d.print}"
  | .clusterid d => s!"%clusterid.{d.print}" | .nclusterid d => s!"%nclusterid.{d.print}"
  | .clusterCtaid d => s!"%cluster_ctaid.{d.print}" | .clusterNctaid d => s!"%cluster_nctaid.{d.print}"
  | .clusterCtarank => "%cluster_ctarank" | .clusterNctarank => "%cluster_nctarank" | .lanemask .le => "%lanemask_le"
  | .lanemask .ge => "%lanemask_ge" | .gridid => "%gridid"

/-- A special register's width, as its syntax block declares it: `%gridid` is `.u64` (S:46978), the others `.u32` or
`.v4.u32` elements (S:46588–47410). -/
def SReg.width : SReg → Nat
  | .gridid => 64 | _ => 32

end Lachesis.PTX
