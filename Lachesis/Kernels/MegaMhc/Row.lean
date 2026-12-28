import Model.Syntax
import Model.Approx

/-!
# One token, in the kernel's arithmetic

A relation on words. The same rounded residual and X1 feed every consumer.
The approximate instructions can round differently in different lanes and
partitions. See arithmetic.md for the layout and reduction order.
-/

namespace Lachesis.MegaMhc

/-- BF16 activation, old residuals and RMS weights. The old mixing coefficients,
scales, biases and scalar parameters are FP32. `fn j r h` is the word delivered
by the weight map at output j, route r and hidden index h. -/
structure RowInput where
  x : Nat → Nat
  residual : Nat → Nat → Nat
  pre : Nat → Nat
  post : Nat → Nat
  comb : Nat → Nat → Nat
  fn : Nat → Nat → Nat → Nat
  scales : Nat → Nat
  bases : Nat → Nat
  weight : Nat → Nat
  hcNormEps : Nat
  preEps : Nat
  postScale : Nat
  sinkhornEps : Nat
  iters : Nat
  normEps : Nat
  normScale : Nat

/-- The new residuals and the normalized activation are BF16. All three sets
of new mixing coefficients are FP32. Both matrices index input route first. -/
structure RowOutput where
  residual : Nat → Nat → Nat
  pre : Nat → Nat
  post : Nat → Nat
  comb : Nat → Nat → Nat
  y : Nat → Nat

/-- One component, also for the two-component instructions. -/
def FP (op : Float.Arith) (xs : List Nat) (v : Nat) : Prop :=
  (AluOp.flt op Float.f32 1 .rn false false).gives xs v

def Narrow (x y : Nat) : Prop :=
  (AluOp.fcvt (.flt Float.f32) Float.bf16 1 1 .rn false false false).gives [x] y

/-- A shift and a mask unpack a BF16 pair, even for NaNs. -/
def wide (x : Nat) : Nat := x * 2^16

/-- A single sequence of intermediate values, including every rounding. -/
def Steps {α : Type} (n : Nat) (first last : α) (step : Nat → α → α → Prop) : Prop :=
  ∃ z : Nat → α, z 0 = first ∧ z n = last ∧ ∀ i < n, step i (z i) (z (i+1))

/-- The two workers' statistics, the twenty products or the twenty X1 statistics.
The first addition to +0 matters for negative zero. -/
def SumFromZero (n : Nat) (x : Nat → Nat) (v : Nat) : Prop :=
  Steps n 0 v fun i c d => FP .add (if i = 0 then [x i, c] else [c, x i]) d

/-- Each round reads both operands from the same previous round. -/
def Butterfly (width : Nat) (masks : List Nat) (op : Float.Arith) (x y : Nat → Nat) : Prop :=
  Steps masks.length x y fun i u v =>
    ∀ l < width, FP op [u l, u (l ^^^ masks.getD i 0)] (v l)

/-- Form each new residual, then combine these BF16 values using the incoming
pre coefficients. Both accumulations take the routes in increasing order. -/
def Post (a : RowInput) (b : RowOutput) (x1 : Nat → Nat) : Prop :=
  ∀ h < 5120,
    (∀ r < 4, ∃ t v, FP .mul [wide (a.x h), a.post r] t ∧
      (Steps 4 t v fun j c d => FP .fma [wide (a.residual j h), a.comb j r, c] d) ∧
      Narrow v (b.residual r h)) ∧
    ∃ v, (Steps 4 0 v fun r c d => FP .fma [wide (b.residual r h), a.pre r, c] d) ∧
      Narrow v (x1 h)

/-- One split's sum of squares. Worker w has the even or odd eight-element
groups. Four lanes have a pair each, the components accumulated separately.
Each component takes `routes` consecutive updates before the next group. -/
def SplitSquares (s routes : Nat) (update : Nat → Nat → Nat → Nat → Prop) (v : Nat) : Prop :=
  ∃ worker : Nat → Nat, SumFromZero 2 worker v ∧ ∀ w < 2,
    ∃ lanes reduced : Nat → Nat, Butterfly 4 [2,1] .add lanes reduced ∧ worker w = reduced 0 ∧
      ∀ l < 4, ∃ pair : Nat → Nat, FP .add [pair 0, pair 1] (lanes l) ∧
        ∀ u < 2, Steps (16 * routes) 0 (pair u) fun i c d =>
          let h := 256 * s + 16 * (i / routes) + 8 * w + 2 * l + u
          update h (i % routes) c d

/-- The mixed-precision FMA widens each operand as in Front.mixed. -/
def AddSquare (x c d : Nat) : Prop :=
  let cvt := AluOp.fcvt (.flt Float.bf16) Float.f32 1 1 .rn false false false
  ∃ u v, cvt.gives [x] u ∧ cvt.gives [x] v ∧ FP .fma [u,v,c] d

/-- Each of the three partitions computes its own scale and shares it across
its packs. 0x394ccccd is 1/5120 rounded to FP32. -/
def Normalize (a : RowInput) (x1 y : Nat → Nat) : Prop :=
  ∃ sq : Nat → Nat, (∀ s < 20, SplitSquares s 1 (fun h _ => AddSquare (x1 h)) (sq s)) ∧
    ∀ p < 3, ∃ total mean t inv scale, SumFromZero 20 sq total ∧
      FP .mul [total, 0x394ccccd] mean ∧ FP .add [mean, a.normEps] t ∧
      Float.Holds .rsqrt false [t] inv ∧ FP .mul [inv, a.normScale] scale ∧
      ∀ q, p * 20 / 3 ≤ q → q < (p+1) * 20 / 3 → ∀ i < 256,
        let h := 256 * q + i
        ∃ u v, FP .mul [wide (x1 h), scale] u ∧ FP .mul [u, wide (a.weight h)] v ∧ Narrow v (y h)

def core : Numerics.Key :=
  { instr := .tc, a := Float.tf32, b := Float.tf32, d := Float.f32, k := 8, arch := Env.b300 }

/-- One of 24 products on one split. For each eight hidden positions all
four routes in turn update the same FP32 accumulator. D37 opens just the
step into which a nonfinite number enters. -/
def Product (a : RowInput) (b : RowOutput) (s j v : Nat) : Prop :=
  Steps 128 0 v fun i c d =>
    let r := i % 4
    let h := 256 * s + 8 * (i / 4)
    d < 2^32 ∧ ∀ z, Numerics.dot core Numerics.blackwell [] []
      ⟨(List.range 8).map (fun e => wide (b.residual r (h+e))), Numerics.operand_length⟩
      ⟨(List.range 8).map (fun e => a.fn j r (h+e)), Numerics.operand_length⟩ c = some z → d = z

/-- Twenty sums of squares padded to a warp. The products instead add
one split at a time. Each of the 24 lanes has its own reciprocal root.
0x46a00000 is 4 × 5120. -/
def Affine (a : RowInput) (b : RowOutput) (v : Nat → Nat) : Prop :=
  let update := fun h r c d =>
    let x := wide (b.residual r h)
    FP .fma [x,x,c] d
  ∃ sq total : Nat → Nat,
    (∀ s < 32, if s < 20 then ∃ x, SplitSquares s 4 update x ∧ FP .add [x,0] (sq s)
               else sq s = 0) ∧
    Butterfly 32 [16,8,4,2,1] .add sq total ∧
    ∀ j < 24, ∃ (parts : Nat → Nat) (prod mean t inv norm : Nat),
      (∀ s < 20, Product a b s j (parts s)) ∧ SumFromZero 20 parts prod ∧
      FP .div [total j, 0x46a00000] mean ∧ FP .add [mean, a.hcNormEps] t ∧
      Float.Holds .rsqrt false [t] inv ∧ FP .mul [prod, inv] norm ∧
      FP .fma [norm, a.scales (min (j / 4) 2), a.bases j] (v j)

/-- The new pre and post coefficients use the sigmoid of the first eight
affine values. The two exponentials here and below use ±log₂ e. -/
def Sigmoid (x y : Nat) : Prop :=
  ∃ z e d, FP .mul [x, 0xbfb8aa3b] z ∧ Float.Holds .ex2 false [z] e ∧
    FP .add [e, 0x3f800000] d ∧ Float.Holds .rcp true [d] y

namespace Scaling

/-- The first row scaling adds epsilon to each normalized exponential. -/
def FirstRow (eps : Nat) (x y : Nat → Nat) : Prop :=
  ∃ peak e total : Nat → Nat, Butterfly 4 [2,1] (.pick true false 2) x peak ∧
    (∀ i < 4, ∃ d z, FP .sub [x i, peak i] d ∧ FP .mul [d, 0x3fb8aa3b] z ∧
      Float.Holds .ex2 false [z] (e i)) ∧
    Butterfly 4 [2,1] .add e total ∧
    ∀ i < 4, ∃ inv, Float.Holds .rcp true [total i] inv ∧ FP .fma [e i, inv, eps] (y i)

/-- Every subsequent scaling adds epsilon to the denominator. -/
def Rescale (eps : Nat) (masks : List Nat) (x y : Nat → Nat) : Prop :=
  ∃ total : Nat → Nat, Butterfly 4 masks .add x total ∧ ∀ i < 4,
    ∃ d inv, FP .add [eps, total i] d ∧ Float.Holds .rcp true [d] inv ∧
      FP .mul [x i, inv] (y i)

/-- Lane 8 + 4r + c pairs with rows r xor 1 and then r xor 2 under
the warp's masks 4 and 24. The first pass always executes. -/
def Sinkhorn (n eps : Nat) (logits out : Nat → Nat → Nat) : Prop :=
  let columns := fun (x y : Nat → Nat → Nat) =>
    ∀ j < 4, Rescale eps [1,2] (fun i => x i j) (fun i => y i j)
  ∃ seed first : Nat → Nat → Nat,
    (∀ i < 4, FirstRow eps (logits i) (seed i)) ∧ columns seed first ∧
    Steps (n-1) first out fun _ x y => ∃ row : Nat → Nat → Nat,
      (∀ i < 4, Rescale eps [2,1] (x i) (row i)) ∧ columns row y

end Scaling

/-- All five outputs from this row's inputs. The matrix comparison uses
the very same sixteen FP32 logits as this computation. -/
def Computes (a : RowInput) (b : RowOutput) (logits : Nat → Nat → Nat) : Prop :=
  ∃ x1 v, Post a b x1 ∧ Normalize a x1 b.y ∧ Affine a b v ∧
    (∀ r < 4, ∃ u w, Sigmoid (v r) u ∧ FP .add [u, a.preEps] (b.pre r) ∧
      Sigmoid (v (4+r)) w ∧ FP .mul [w, a.postScale] (b.post r)) ∧
    (∀ i < 4, ∀ j < 4, logits i j = v (8 + 4*i + j)) ∧
    Scaling.Sinkhorn a.iters a.sinkhornEps logits b.comb

end Lachesis.MegaMhc
