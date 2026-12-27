import Kernels.SparseAttention.Contract
import Proofs.Kit.Value.Final
import Model.Approx

/-!
# What is computed on each rank

Each half g of the 64-head buffer has its own witness for heads 32g through 32g+31.
Warps g and g+2 exchange partial products, maxima and denominators. Each warp votes
over just those 32 heads. Keep the two rescaling factors separate since PTX bounds
each approximation independently. A padded half may be unwritten. A full call may
use both halves. The caller retains the output and log-sum-exp (host.md).

The first specification follows physical reads, even the stale finite values that a skipped
gather can leave under a mask. The second takes just the selected positions. For ordinary
finite data the same witness works for both. Then compare with the real softmax.
-/

namespace Lachesis.SparseAttention
open Front
open Lachesis.Float (f32 bf16 Arith)

section
variable (k : KLaunch) (d : KDecoded)

def byte (p : Nat) : Nat :=
  match (k.allocLoc 1 p).map (k.init d) with
  | some (.num x) => x
  | _ => 0

def bf (p : Nat) := byte k d p + 256 * byte k d (p+1)
def query (r h e : Nat) := bf k d (Arr.q.addr k + 2 * (576 * (64 * r + h) + e))
def cache (s e : Nat) := if s < pool k then bf k d (Arr.kv.addr k + 2 * (576 * s + e)) else 0

/-- K4209–4245. Only a uniformly negative group, or one wholly above the cache, may skip.
A group comprises four consecutive slots every sixteen, four times. -/
def skipped (r t u : Nat) : Bool :=
  let v := fun i => slot k r (64*t + 4*u + 16*(i/4) + i%4)
  2 < t && ((List.range 16).all (fun i => 2^31 ≤ v i) ||
    (List.range 16).all (fun i => pool k ≤ v i && v i < 2^31))

/-- Last tile in this row to fill this position in the three-stage ring.
The first three tiles cannot skip. -/
def resident (r t j : Nat) : Nat :=
  (List.range (t+1)).foldl (fun z a =>
    if a%3 == t%3 && !skipped k r a (j/4%4) then a else z) 0

/-- On the selected list alone, zero elsewhere. For the physical calculation use the
resident main data and the current rotary data, including at masked positions. -/
def operand (logical : Bool) (r t j e : Nat) :=
  if logical && !selected k r (64*t+j) then 0 else
  let a := if logical || 512 ≤ e then t else resident k r t j
  cache k d (slot k r (64*a+j)) e

/-- Only this half of this query and the cache slots named by this row's visited tiles.
The mask is applied after the products, so include in-range slots past the count. -/
def Written (r g : Nat) : Prop :=
  k.Written (Arr.q.addr k + 1152 * (64*r + 32*g)) (32*1152) ∧
  ∀ i < 64 * tiles k r, slot k r i < pool k → k.Written (Arr.kv.addr k + 1152 * slot k r i) 1152

end

/-! ## Word operations -/

def negInf : Nat := 0xff800000
def posInf : Nat := 0x7f800000
def one : Nat := 0x3f800000
def ln2 : Nat := 0x3f317218

def op (a : Arith) := AluOp.flt a f32 1 .rn false false
def G (a : Arith) (xs : List Nat) (y : Nat) : Prop := (op a).gives xs y
def Half (x y : Nat) : Prop := (AluOp.fcvt (.flt f32) bf16 1 1 .rn false false false).gives [x] y
def cmp (rel : Float.Rel) (x y : Nat) := rel.holds ((f32.ex false x).cmp (f32.ex false y))

def core : Numerics.Key := { instr := .tc, a := bf16, b := bf16, d := f32, k := 16, arch := Env.b300 }

/-- Sixteen products per instruction. A nonfinite input gives an arbitrary 32-bit result (D37). -/
def Chain (n : Nat) (a b : Nat → Nat) (c w : Nat) : Prop :=
  ∃ z : Nat → Nat, z 0 = c ∧ z n = w ∧ ∀ i < n, z (i+1) < 2^32 ∧
    ∀ v, Numerics.dot core Numerics.blackwell [] []
      ⟨(List.range 16).map (fun e => a (16*i+e)), Numerics.operand_length⟩
      ⟨(List.range 16).map (fun e => b (16*i+e)), Numerics.operand_length⟩ (z i) = some v → z (i+1) = v

/-- Rotary first. Each half then takes 64 features out of every 128. -/
def feature (b i : Nat) :=
  if i < 32 then 512 + 32*b + i else 128*((i-32)/64) + 64*b + (i-32)%64

/-- The warp retaining keys 32b through 32b+31 masks its own part before adding its peer's part. -/
def Score (q v : Nat → Nat) (useKey : Bool) (b s : Nat) : Prop :=
  let part := fun a x => Chain 18 (q ∘ feature a) (v ∘ feature a) 0 x
  ∃ x y, part b x ∧ part (1-b) y ∧ G .add [if useKey then x else negInf, y] s

def Fold (a : Arith) (x : Nat) (v : Nat → Nat) (w : Nat) : Prop :=
  ∃ z : Nat → Nat, z 0 = x ∧ z 16 = w ∧ ∀ i < 16, G a [z i, v i] (z (i+1))

def high := Arith.pick true false 2

def Peak (s : Nat → Nat) (scale w : Nat) : Prop :=
  ∃ a b m, Fold high negInf s a ∧ Fold high negInf (fun i => s (16+i)) b ∧
    G high [a,b] m ∧ G .mul [m,scale] w

def Total (p : Nat → Nat) (old factor w : Nat) : Prop :=
  ∃ a b c, Fold .add 0 (fun i => p (2*i)) a ∧ Fold .add 0 (fun i => p (2*i+1)) b ∧
    G .add [a,b] c ∧ G .fma [old,factor,c] w

/-- K2127–2152. Normalize a subnormal, split off a signed exponent and evaluate the
compiler's polynomial, including the extra rounded multiplication before its last FMA. -/
def LogWord (u w : Nat) : Prop :=
  let tiny := cmp ⟨true,false,false,false⟩ u 0x00800000
  ∃ x, (if tiny then G .mul [u,0x4b000000] x else x = u) ∧
    (if cmp ⟨false,true,false,false⟩ x 0 then w = negInf
     else if 0x7f7fffff < x then G .fma [x,posInf,posInf] w
     else
      let e := (AluOp.sub 32).apply [x,1059760811] &&& 0xff800000
      let coeff := [0x3e1039f6,0xbdf8cdcc,0x3e0f2955,0xbe2ad8b9,0x3e4ced0b,0xbe7fff22,0x3eaaaa78,0xbf000000]
      ∃ (y : Nat) (p : Nat → Nat) (a b c f : Nat),
        G .add [(AluOp.sub 32).apply [x,e],0xbf800000] y ∧ p 0 = 0xbe055027 ∧
        (∀ i < 8, G .fma [p i,y,coeff.getD i 0] (p (i+1))) ∧
        G .mul [y,p 8] a ∧ G .fma [a,y,y] b ∧
        (AluOp.fcvt (.int 32 true) f32 1 1 .rn false false false).gives [e] c ∧
        G .fma [c,0x34000000,if tiny then 0xc1b80000 else 0] f ∧ G .fma [f,ln2,b] w)

/-! ## One row in a pair of warps -/

structure Lane where
  score : Nat → Nat
  peak : Nat
  both : Nat
  change : Nat
  top : Nat
  center : Nat
  factor : Nat
  power : Nat → Nat
  rounded : Nat → Nat
  total : Nat

structure Row where
  lane : Nat → Nat → Nat → Lane
  acc : Nat → Nat → Nat → Nat
  denominator : Nat → Nat → Nat
  reciprocal : Nat → Nat → Nat
  out : Nat → Nat → Nat
  lse : Nat → Nat

def Row.moves (w : Row) (t b : Nat) : Bool :=
  (List.range 32).any fun h => cmp ⟨false,false,true,false⟩ (w.lane t b h).change 0x40c00000

def Row.live (w : Row) (b : Nat) : Bool :=
  (List.range 32).any fun h => cmp ⟨true,false,true,true⟩ (w.denominator b h) 0

def Lane.sum (x : Lane) := if x.top = negInf then 0 else x.total
def Lane.shift (x : Lane) := if x.top = negInf then negInf else x.center

section
variable (k : KLaunch) (d : KDecoded) (r g : Nat) (logical : Bool) (w : Row)

/-- The word operations of a lane in one tile, including both warp-wide decisions
that can affect its state. -/
def Update (t b h : Nat) : Prop :=
  let x := w.lane t b h
  let y := w.lane (t-1) b h
  let old := if t = 0 then 0xf149f2ca else y.center
  let s := scale2 k
  (∀ i < 32, let j := 32*b+i
             Score (query k d r (32*g+h)) (operand k d logical r t j) (selected k r (64*t+j)) b (x.score i)) ∧
  Peak x.score s x.peak ∧ G high [x.peak,(w.lane t (1-b) h).peak] x.both ∧
  G high [if t = 0 then negInf else y.top,x.both] x.top ∧ G .sub [x.both,old] x.change ∧
  (if w.moves t b then G high [x.both,old] x.center ∧
     ∃ delta, G .sub [old,x.center] delta ∧ Float.Holds .ex2 false [delta] x.factor
   else x.center = old ∧ x.factor = one) ∧
  (∃ z, G .neg [x.center] z ∧ ∀ i < 32, ∃ a, G .fma [x.score i,s,z] a ∧
    Float.Holds .ex2 false [a] (x.power i) ∧ Half (x.power i) (x.rounded i)) ∧
  Total x.power (if t = 0 then 0 else y.total) x.factor x.total

/-- PV uses the rounded probabilities, four 16-term products per column.
The warp owning column e rescales that column only when its vote says so. -/
def Product (t h e : Nat) : Prop :=
  let b := e/128%2
  let p := fun j => (w.lane t (j/32) h).rounded (j%32)
  let v := fun j => operand k d logical r t j e
  let old := w.acc (t-1) h e
  ∃ c, (if t = 0 then c = 0 else if w.moves t b then G .mul [old,(w.lane t b h).factor] c else c = old) ∧
    Chain 4 p v c (w.acc t h e)

def Finish (b h : Nat) : Prop :=
  let t := tiles k r - 1
  let x := w.lane t b h
  let u := w.denominator b h
  G .add [x.sum,(w.lane t (1-b) h).sum] u ∧
  (if w.live b then ∃ y a f, G .sub [negInf,x.shift] y ∧ Float.Holds .ex2 false [y] a ∧
      G .add [u,a] f ∧ Float.Holds (.div false) false [one,f] (w.reciprocal b h)
   else w.reciprocal b h = one) ∧
  (∀ e < 512, e/128%2 = b → ∃ y, G .mul [if w.live b then w.acc t h e else 0,w.reciprocal b h] y ∧ Half y (w.out h e)) ∧
  (b = 0 → ∃ l z, LogWord u l ∧ G .fma [x.shift,ln2,l] z ∧
    w.lse h = if z = negInf then posInf else z)

def Computes : Prop :=
  (∀ t < tiles k r, ∀ b < 2, ∀ h < 32, Update k d r g logical w t b h) ∧
  (∀ t < tiles k r, ∀ h < 32, ∀ e < 512, Product k d r logical w t h e) ∧
  ∀ b < 2, ∀ h < 32, Finish k r w b h

end

/-! ## Error against real sparse attention at the supplied log₂ scale -/

noncomputable section

def value (f : Float.Fmt) (x : Nat) : ℝ := ((f.ex false x).toRat : ℝ)
def finiteSmall (x : Nat) : Prop := (bf16.ex false x).fin ∧ |value bf16 x| ≤ 2^16

variable (k : KLaunch) (d : KDecoded) (r : Nat)

/-- A sufficient condition for discarding everything under a mask, independent of the
answer and of any execution. In particular the other half of Q may be unwritten. -/
def Ordinary (g : Nat) : Prop :=
  (f32.ex false (scale2 k)).pos ∧ 1 / 2^16 ≤ value f32 (scale2 k) ∧ value f32 (scale2 k) ≤ 1 ∧
  (∀ h < 32, ∀ e < 576, finiteSmall (query k d r (32*g+h) e)) ∧
  ∀ i < 64 * tiles k r, ∀ e < 576, finiteSmall (cache k d (slot k r i) e)

/-- The positions form a set. The slots can repeat. -/
def kept := (Finset.range (count k r)).filter fun i => selected k r i

def term (h i e : Nat) : ℝ :=
  value bf16 (query k d r h e) * value bf16 (cache k d (slot k r i) e)
/-- Natural exponential scale. The interval in Close covers both the actual host scale
and the effective scale after conversion to the kernel's base-two word. -/
def weight (a : ℝ) (h i : Nat) : ℝ :=
  Real.exp (a * ∑ e ∈ Finset.range 576, term k d r h i e)
def mass (a : ℝ) (h : Nat) : ℝ := ∑ i ∈ kept k r, weight k d r a h i
def mean (a : ℝ) (h e : Nat) (f : ℝ → ℝ) : ℝ :=
  (∑ i ∈ kept k r, weight k d r a h i * f (value bf16 (cache k d (slot k r i) e))) / mass k d r a h

/-- Bound the score's sum of absolute products before cancellation. Scale in base two. -/
def Size (h : Nat) (s : ℝ) : Prop :=
  0 ≤ s ∧ s ≤ 1024 ∧ ∀ i ∈ kept k r,
    value f32 (scale2 k) * (∑ e ∈ Finset.range 576, |term k d r h i e|) ≤ s

/-- The componentwise error uses the exact softmax average of the magnitudes plus a
smaller term in the largest magnitude. It does not promise relative accuracy near zero.
An empty list has a sentinel, not a finite logarithm. -/
def Close (h e o l : Nat) : Prop :=
  if kept k r = ∅ then o = 0 ∧ l = posInf
  else ∀ a : ℝ, |a - Real.log 2 * value f32 (scale2 k)| ≤ value f32 (scale2 k) / 2^20 →
    ∀ s, Size k d r h s →
    (bf16.ex false o).fin ∧ (f32.ex false l).fin ∧
    |value f32 l - Real.log (mass k d r a h)| ≤ 1/2^11 + s/2^15 ∧
    ∀ m : ℝ, 1/2^100 ≤ m → (∀ i ∈ kept k r, |value bf16 (cache k d (slot k r i) e)| ≤ m) →
      |value bf16 o - mean k d r a h e id| ≤
        (9/2^10 + s/2^14) * mean k d r a h e abs + m/2^11

variable {E : Type} (X : Exec (ids (Fin k.nctas × Fin k.nthreads) Nat Nat Loc) E)

def Final (a n v : Nat) : Prop := ∃ ls, bytesAt k a n = some ls ∧ ∀ w, Ends X ls w ↔ w = v

def Stores (g : Nat) (w : Row) : Prop :=
  ∀ h < 32, let a := 64*r+32*g+h
            Final k X (Arr.lse.addr k + 4*a) 4 (w.lse h) ∧
            ∀ e < 512, Final k X (Arr.out.addr k + 2*(512*a+e)) 2 (w.out h e)

/-- Every complete execution, including all successful work transfers and all copy orders.
No global write escapes the three outputs. -/
def Output : Prop :=
  (∀ i < rows k, ∀ g < 2, ∃ w, Stores k i X g w ∧ (Written k i g →
    Computes k d i g false w ∧ (Ordinary k d i g →
      Computes k d i g true w ∧ ∀ h < 32, ∀ e < 512,
        Close k d i (32*g+h) e (w.out h e) (w.lse h)))) ∧
  ∀ a l, X.Writes a → ¬X.IsInit a → X.In a l → X.space l = .global →
    ∃ b ∈ [Arr.out, .mx, .lse], ∃ i < b.size k, k.allocLoc 1 (b.addr k + i) = some l

end

end Lachesis.SparseAttention
