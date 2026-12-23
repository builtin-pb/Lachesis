import Proofs.Snapshot.Fp8Cast.Decode.Program
import Proofs.Snapshot.Fp8Cast.Pipeline.Script
import Proofs.Kit.Flow.Rewrite
import Proofs.Snapshot.Shared.Decode.Strings

/-! # What each thread of the cast does, line by line

`script` is the kernel read as a pipeline. Thread 0 makes four mbarriers, then for each stage `q` starts the copy that
fills half `q mod 2` of `in_sh`; every thread waits for it, casts its 32 numbers of the stage into half `q mod 2` of
`out_sh`, and meets the others at a barrier, after which thread 0 starts the copy out. `compiled` checks the script
against the decoded kernel, for each kind of thread and launch. -/

namespace Lachesis.Cast
open Front Flow Pipeline

/-- The host passes no `noop`, passes one that is not 1, or asks for no cast. -/
inductive Noop | absent | cast | skip
  deriving DecidableEq, Repr

/-- What decides a thread's branches: which addresses the host passes, and the thread's place. -/
structure Kind where
  noop : Noop
  /-- The host passes `scale`, `amax`. -/
  scale : Bool
  amax : Bool
  /-- The first thread of its block, of its warp; in warp 0; one of the block's first four; of the first block. -/
  lead : Bool
  head : Bool
  first : Bool
  four : Bool
  home : Bool
  deriving DecidableEq, Repr

/-- The kinds there are. -/
def kinds : List Kind :=
  [Noop.absent,.cast,.skip].flatMap fun n => [true,false].flatMap fun s => [true,false].flatMap fun a =>
    [⟨n,s,a,true,true,true,true,true⟩,⟨n,s,a,true,true,true,true,false⟩,⟨n,s,a,false,false,true,true,false⟩,
      ⟨n,s,a,false,false,true,false,false⟩,⟨n,s,a,false,true,false,false,false⟩,⟨n,s,a,false,false,false,false,false⟩]

/-! ## Names beside the lines' results -/

/-- The thread's index in its block and the block's in the grid. -/
abbrev TID := 2000
abbrev CTA := 2001
/-- The first byte of the block's numbers in `input` and in `output`. -/
abbrev SRC := 2002
abbrev DST := 2003
/-- The thread's first number in `in_sh` and in `out_sh`. -/
abbrev IN := 2004
abbrev OUT := 2005
/-- The scale the thread multiplies by. -/
abbrev SCALE := 2006

/-- The thread's and the block's addresses under one name each. -/
def places : Rules :=
  [(.binary (.add 64) (.var 0) (.binary (.shl 64) (.binary (.mulWide 32 false) (.var CTA) (.lit 16384)) (.lit 1)), .var SRC),
    (.binary (.add 64) (.var 1) (.binary (.mulWide 32 false) (.var CTA) (.lit 16384)), .var DST),
    (.binary (.add 32) (.lit 1024) (.binary (.shl 32) (.var TID) (.lit 1)), .var IN),
    (.binary (.add 32) (.lit 17408) (.var TID), .var OUT)]

def bit (b : Bool) : Term := .lit b.toNat

/-- The outcomes of the tests on the arguments, up to the scale's load. -/
def opening (n : Noop) (scale : Bool) : Rules :=
  (if n = .absent then [] else
    [(.binary (.fsetp ⟨false,true,false,false⟩ Float.f32 false 1) (.var 9) (.lit one), bit (n = .skip))]) ++
  [(.binary (.setp .eq 64 false) (.var 5) (.lit 0), bit (n = .absent)),
    (.binary (.setp .eq 64 false) (.var 4) (.lit 0), bit !scale)]

/-- Whether the thread is its block's first. -/
def leading (lead : Bool) : Rules :=
  [(.binary (.setp .ne 32 false) (.var TID) (.lit 0), bit !lead),
    (.binary (.setp .eq 32 false) (.var TID) (.lit 0), bit lead)]

/-- The tests past the last stage. -/
def closing (k : Kind) : Rules :=
  [(.binary (.setp .eq 64 false) (.var 2) (.lit 0), bit !k.amax),
    (.binary (.setp .ne 32 false) (.binary (.and 32) (.var TID) (.lit 31)) (.lit 0), bit !k.head),
    (.binary (.setp .ne 32 false) (.binary (.shr 32 false) (.var TID) (.lit 5)) (.lit 0), bit !k.first),
    (.binary (.setp .gt 32 false) (.var TID) (.lit 3), bit !k.four),
    (.binary (.setp .eq 32 false) (.binary (.or 32) (.var TID) (.var CTA)) (.lit 0), bit k.home),
    (.binary (.setp .eq 64 false) (.var 3) (.lit 0), bit false)]

/-- The scale's load, or 1, under one name. -/
def scaling (scale : Bool) : Rules := [(if scale then .var 18 else .lit one, .var SCALE)]

/-! ## The script -/

/-- The line of the first load of stage `q`, and of its `i`th. -/
def first (q : Nat) : Nat := [67,320,576,817].getD q 0
def fetch (q i : Nat) : Nat := first q + 7*i + (if i = 0 then 0 else if q = 0 then 3 else 1)

/-- The line that rounds the `i`th number of stage `q` to FP8, and the one that stores it. -/
def round (q i : Nat) : Nat := fetch q i + if i = 0 then 6 else 5
def keep (q i : Nat) : Nat := round q i + if q = 0 ∧ i = 0 then 3 else 1

def widen : AluOp := .fcvt (.flt Float.bf16) Float.f32 1 1 .rn false false false
def magnitude : AluOp := .flt .abs Float.f32 1 .rn false false
def larger : AluOp := .flt (.pick true false 2) Float.f32 1 .rn false false
def times : AluOp := .flt .mul Float.f32 1 .rn false false
/-- Two lanes: a constant 0 above the number. -/
def narrow : AluOp := .fcvt (.flt Float.f32) Float.e4m3 2 1 .rn false false true
def inverse : AluOp := .flt .div Float.f32 1 .rn false false

/-- The thread's `i`th number of stage `q`: loaded, widened, taken into the running maximum, scaled, rounded, stored. -/
def cast (q i : Nat) : Script Term :=
  let p := fetch q i
  let top : List Term := if i = 0 then (if q = 0 then [.var (p+2),.lit 0] else [.var (fetch (q-1) 31 + 3),.var (p+2)])
    else [.var (fetch q (i-1) + 3),.var (p+2)]
  [(p,.load (.sp .shared) 2 (.disp (.var IN) 32 ((8192*(q%2) + 256*i : Nat) : Int))),
    (p+1,.alu widen [.var p]), (p+2,.alu magnitude [.var (p+1)]), (p+3,.alu larger top),
    (p+4,.alu times [.var SCALE,.var (p+1)]), (round q i,.alu narrow [.lit 0,.var (p+4)]),
    (keep q i,.store (.sp .shared) 1 (.disp (.var OUT) 32 ((4096*(q%2) + 128*i : Nat) : Int)) (.var (round q i)))]

/-- `n` bytes past a named address. -/
def past (v n : Nat) : Term := .disp (if n = 0 then .var v else .binary (.add 64) (.var v) (.lit n)) 64 0

def flush : Act Term := .fence (.proxy (.sp .shared))

/-- Stage `q`'s copy in, at line `p`: thread 0 starts it and expects its bytes; the others only arrive, at line `p'`. -/
def refill (lead : Bool) (q p p' : Nat) : Script Term :=
  if lead then [(p,.fill (.lit (1024 + 8192*(q%2))) (past SRC (8192*q)) (.lit 8192) (.lit (25600 + 8*q))),
      (p+1,.arrive (.lit (25600 + 8*q)) (.lit 8192))]
    else [(p',.arrive (.lit (25600 + 8*q)) (.lit 0))]

/-- Stage `q`'s copy out, started by thread 0, with what it waits for. -/
def ship (lead : Bool) (q p : Nat) : Script Term :=
  if lead then [(p,.drain (past DST (4096*q)) (.lit (17408 + 4096*(q%2))) (.lit 4096)), (p+1,.commit),
    (p+2,.settle (.groupRead 1))] else []

def stage (q : Nat) : Script Term := (List.range 32).flatMap (cast q)

/-- A step of a warp's maximum: the lane takes in the value `n` lanes above it. -/
def gather (p n : Nat) (v : Term) : Script Term := [(p,.shuffle n v), (p+1,.alu larger [v,.var p])]

/-- The block's maximum, raised into `amax`. -/
def combine (k : Kind) : Script Term :=
  gather 1057 16 (.var 1038) ++ gather 1059 8 (.var 1058) ++ gather 1061 4 (.var 1060) ++ gather 1063 2 (.var 1062) ++
  gather 1065 1 (.var 1064) ++
  (if k.head then [(1073,.store (.sp .shared) 4 (.disp (.binary (.add 32) (.lit 25632)
    (.binary (.shl 32) (.binary (.shr 32 false) (.var TID) (.lit 5)) (.lit 2))) 32 0) (.var 1066))] else []) ++
  [(1074,.bar)] ++
  (if k.first then
    (if k.four then [(1084,.load (.sp .shared) 4 (.disp (.binary (.add 32) (.lit 25632) (.binary (.shl 32) (.var TID) (.lit 2))) 32 0))] else []) ++
    gather 1085 2 (if k.four then .var 1084 else .lit 0) ++ gather 1087 1 (.var 1086) else []) ++
  (if k.lead then [(1093,.raise (.max 32 true) (.disp (.var 2) 64 0) (.var 1088))] else [])

/-- The four mbarriers, one a stage. -/
def prepare (lead : Bool) : Script Term :=
  if lead then [(24,.init (.lit 25600) (.lit 128)), (26,.init (.lit 25608) (.lit 128)), (28,.init (.lit 25616) (.lit 128)),
    (30,.init (.lit 25624) (.lit 128)), (31,flush)] else []

/-- Block 0's thread 0 stores one over the scale; thread 0 of each block ends its mbarriers. -/
def conclude (k : Kind) : Script Term :=
  (if k.amax then combine k else []) ++
  (if k.lead && k.home then [(1100,.alu inverse [.lit one,.var SCALE]), (1102,.store (.sp .global) 4 (.disp (.var 3) 64 0) (.var 1100))] else []) ++
  (if k.lead then [(1106,.inval (.lit 25600)), (1108,.inval (.lit 25608)), (1110,.inval (.lit 25616)), (1112,.inval (.lit 25624))] else []) ++
  [(1113,.exit)]

/-! ## The legs

What the registers hold where one leg ends and the next begins: the arguments, the thread's addresses, the running
maximum and the test that names thread 0. -/

def frame : List (Nat × Value) :=
  [(4,some (.var 2)),(5,some (.var 3)),(12,some (.var CTA)),(15,some (.var SCALE)),(17,some (.var TID))]

def block : Term := .binary (.mulWide 32 false) (.var CTA) (.lit 16384)

def cut (p : Nat) (more : List (Nat × Value)) : Cut := ⟨p,frame ++ more⟩

def start : Cut := ⟨0,[(0,some (.var CTA)),(1,some (.var TID))]⟩

def loaded (scale : Bool) : Cut := ⟨19,[(1,some (.var TID)),(2,some (.var 0)),(3,some (.var 1)),(4,some (.var 2)),(5,some (.var 3)),
  (12,some (.var CTA)),(13,some block),(15,some (if scale then .var 18 else .lit one))]⟩

def ready : Cut := cut 60 [(3,some (.var 1)),(13,some block),(25,some (.var SRC))]

def notLead : Term := .binary (.setp .ne 32 false) (.var TID) (.lit 0)

/-- The register of the running maximum past stage `q`, and the line that leaves it there. -/
def peak (q : Nat) : Nat × Value := ([245,457,672,875].getD q 0,some (.var (fetch q 31 + 3)))

def held (q : Nat) : List (Nat × Value) :=
  [peak q,(25,some (.var SRC)),(52,some (.var IN)),(61,some (.var OUT)),(248,some (.var DST))]

/-- After stage `q`, before the branch that tells thread 0 apart. -/
def done (q : Nat) : Cut := cut ([297,547,803,1044].getD q 0) (([49,266,481,684].getD q 0,some notLead) :: held q)

/-- Before stage `q + 1`. -/
def due (q : Nat) : Cut := cut ([315,571,812].getD q 0) (held q)

def params : Script Term :=
  [(0,.load (.sp .param) 8 (.lit 262144)), (1,.load (.sp .param) 8 (.lit 524288)), (2,.load (.sp .param) 8 (.lit 786432)),
    (3,.load (.sp .param) 8 (.lit 1048576)), (4,.load (.sp .param) 8 (.lit 1310720)), (5,.load (.sp .param) 8 (.lit 1835008))]

def finish : Cut := ⟨1115,[]⟩

/-- The arguments, whether to cast at all, and the scale. -/
def openLeg (n : Noop) (scale : Bool) : Leg where
  rules := opening n scale
  acts := params ++ (if n = .absent then [] else [(9,.load (.sp .global) 4 (.disp (.var 5) 64 0))]) ++
    (if n = .skip then [(1113,.exit)] else if scale then [(18,.load (.sp .global) 4 (.disp (.var 4) 64 0))] else [])
  cut := if n = .skip then finish else loaded scale

/-- The mbarriers, and the first two copies in. -/
def readyLeg (lead scale : Bool) : Leg where
  rules := places ++ leading lead ++ scaling scale
  acts := prepare lead ++ [(35,.bar)] ++ refill lead 0 40 44 ++ refill lead 1 53 58 ++ [(59,flush)]
  cut := ready

/-- Stage `q`: wait for its copy, cast, meet. -/
def castLeg (q : Nat) : Leg where
  rules := places
  acts := [([62,318,574,815].getD q 0,.wait (.lit (25600 + 8*q)))] ++ stage q ++
    [([294,545,801,1042].getD q 0,flush), ([295,546,802,1043].getD q 0,.bar)]
  cut := done q

/-- Between stages `q` and `q + 1`: the copy out of the one, and the copy in for a later one. -/
def turnLeg (lead : Bool) (q : Nat) : Leg where
  rules := leading lead
  acts := match q with
    | 0 => ship lead 0 300 ++ refill lead 2 308 313 ++ [(314,flush)]
    | 1 => ship lead 1 552 ++ [(556,.bar)] ++ refill lead 3 568 560 ++ [(570,flush)]
    | _ => ship lead 2 807 ++ [(810,.bar), (811,flush)]
  cut := due q

/-- The last copy out, `amax`, and one over the scale. -/
def endLeg (k : Kind) : Leg where
  rules := leading k.lead ++ closing k
  acts := ship k.lead 3 1049 ++ (if k.lead then [(1052,.settle (.group true 0))] else []) ++ [(1053,.bar)] ++ conclude k
  cut := finish

def legs (k : Kind) : List Leg :=
  openLeg k.noop k.scale :: if k.noop = .skip then [] else
    [readyLeg k.lead k.scale, castLeg 0, turnLeg k.lead 0, castLeg 1, turnLeg k.lead 1, castLeg 2, turnLeg k.lead 2,
      castLeg 3, endLeg k]

/-- The whole thread. -/
def script (k : Kind) : Script Term := (legs k).flatMap (·.acts)

end Lachesis.Cast
