import Kernels.GatedDelta.Sites

/-! # Two uses of one byte by two roles

Whatever two roles do to one stage of a buffer, one of them writing, stands in causal order: at one chunk in the order
of the ranks, else the earlier chunk's first. The scripts' pieces are closed, so the kernel finds for every pair of uses
the arrival and the wait. -/

namespace Lachesis.GatedDelta
open Front Flow Protocol

/-- The uses of a buffer in a role's pieces. -/
def usesOf (r : Role) (z : Zone) : List (List Cue × Cue × Use) := (texts r).flatMap fun B => B.flatMap fun c => (c.uses.filter fun u => decide (u.zone = z)).map fun u => (B,c,u)

/-- What of a piece stands before a cue. -/
def fore (B : List Cue) (c : Cue) (a : Nat := 0) : Window := window (B.filter fun x => Nat.blt x.pos c.pos) a

/-- Any two uses that conflict satisfy the check. -/
def pairsOf (z : Zone) (r r' : Role) (ok : List Cue → Cue → Use → List Cue → Cue → Use → Bool) : Bool :=
  (usesOf r z).all fun x => (usesOf r' z).all fun y => !(x.2.2.write || y.2.2.write) || ok x.1 x.2.1 x.2.2 y.1 y.2.1 y.2.2

abbrev Test := List Cue → Cue → Use → List Cue → Cue → Use → Bool
/-- At one chunk: an arrival of the one and a wait of the other are between. -/
def sameT (h : List (Nat × Nat)) (z : Zone) (r r' : Role) : Test := fun B c u B' c' u' =>
  Nat.blt (rank z r' c'.pos) (rank z r c.pos) || Nat.blt (rank z r c.pos) (rank z r' c'.pos) && Link.later h false (window B) (fore B' c') (0,c.pos) u 0 u'
/-- At a later chunk of the stage. -/
def nextT (h : List (Nat × Nat)) : Test := fun B c u B' c' u' => Link.later h true (window B) (fore B' c') (0,c.pos) u 0 u'
/-- At a later chunk, the chunk of the first use and the next one looked at. -/
def twiceT (h : List (Nat × Nat)) : Test := fun B c u B' c' u' => Link.near h (window B ++ window B 1) (window B' ++ fore B' c' 1) (0,c.pos) u u'
/-- The products' use of the state behind the state's own of the same chunk or an earlier. -/
def aheadT (h : List (Nat × Nat)) : Test := fun B c u B' c' u' => Nat.blt (rank .state .state c.pos) (rank .state .second c'.pos) && Link.near h (window B ++ window (State.block false)) (fore B' c') (0,c.pos) u u' && Link.near h (window B ++ window (State.block true)) (fore B' c') (0,c.pos) u u'
/-- The inverse's use, `a` chunks on. -/
def pastT (a : Nat) (h : List (Nat × Nat)) : Test := fun B c u B' c' u' => Nat.blt 1288 c'.pos || Nat.beq u'.j 1 || Link.near h (window B) (window B' a) (0,c.pos) u u'

/-- The inverse's use where the pair's own waits order it. -/
def lateT (h : List (Nat × Nat)) : Test := fun B c u B' c' u' => !(Nat.blt 1288 c'.pos || Nat.beq u'.j 1) || Link.later h true (window B) (fore B' c') (0,c.pos) u 0 u'
/-- What the state's thread has done before a use: in the task's opening also the closing of the task before. -/
def before (B : List Cue) (c : Cue) : Window := if B.any fun x => Nat.beq x.pos 2230 then window State.closing ++ fore B c else fore B c
/-- The state's use at a later chunk than the products'. -/
def backT : Test := fun B c u B' c' u' => (window B).any fun p₁ => decide (p₁.2.sync = .tell .state false 0 1 (.fixed 0) (some .commit)) &&
  (before B' c').any fun p₀ => decide (p₀.2.sync = .wait .state false 0 0) && Link.by_ (window B) (before B' c') (0,c.pos) u u' p₁ p₀

/-- The lines of an arrival and a wait that order the uses of two roles. -/
def links (z : Zone) (r r' : Role) : List (Nat × Nat) :=
  let each (as bs : List Nat) := as.flatMap fun a => bs.map fun b => (a,b)
  match z, r, r' with
  | .key, .first, .loader => each [52,53] [0]
  | .key, .second, .loader => [(53,0)]
  | .key, .loader, .first => each [2,3] [2,14]
  | .key, .loader, .second => each [2,3] [1]
  | .query, .first, .loader => each [50,51] [10]
  | .query, .second, .loader => [(25,10)]
  | .query, .loader, .first => each [12,13] [25,37]
  | .query, .loader, .second => each [12,13] [2]
  | .value, .loader, .state => each [22,23] [2940]
  | .gate, .inverse, .output => each [985,986] [0,20,40,60,80]
  | .gate, .state, .output | .prod, .state, .output => each [2936] [0,20,40,60,80]
  | .gate, .output, .inverse => each [5,25,45,65,85] [562,576]
  | .gate, .output, .state | .prod, .output, .state => each [5,25,45,65,85] [2447]
  | .beta, .inverse, .output => each [1753,1895] [6,26,46,66,86]
  | .beta, .output, .inverse => each [9,29,49,69,89] [990,1004]
  | .inverse, .inverse, .second => each [1752,1894] [28]
  | .inverse, .second, .inverse => [(35,1154),(35,1018),(44,1991)]
  | .weights, .inverse, .second => each [1990,2086] [37]
  | .weights, .second, .inverse => each [44] [1896,1991]
  | .output, .state, .output => [(3738,100)]
  | .output, .output, .state => [(105,3587)]
  | .kk, .inverse, .first => [(1047,26),(1047,38),(1183,26),(1183,38)] ++ each [1047,1183,1989,2085] [1,13]
  | .kk, .first, .inverse => each [12,24,36,48] [1025,1161] ++ each [36,48] [1898,1994]
  | _, .state, .second => [(2727,4),(3161,27),(3582,38)]
  | _, .second, .state => [(14,2959),(34,3298),(24,3162),(45,3593)]
  | _, _, _ => []

def roles : List Role := [.inverse,.state,.first,.second,.loader,.output]

/-- What the evaluation says of a buffer: of two uses at one chunk, and of two at different ones. The value's return by
the state's warps, the inverse's next filling and the state itself are looked at apart. -/
def sameOk (z : Zone) : Bool := roles.all fun r => roles.all fun r' => decide (r = r') || pairsOf z r r' (sameT (links z r r') z r r')
def nextOk (z : Zone) : Bool := roles.all fun r => roles.all fun r' => decide (r = r') || decide ((z,r,r') ∈ [(Zone.value,Role.state,Role.loader),(.inverse,.second,.inverse)]) ||
  pairsOf z r r' ((if z.depth = 1 then twiceT else nextT) (links z r r'))

end Lachesis.GatedDelta
