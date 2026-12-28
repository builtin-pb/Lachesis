import Kernels.FA4Backward.Results
import Kernels.FA4Causal.Reckon

/-! # Internal obligations for the backward proof

Use a common arithmetic trace for the three gradients. In particular, identify
each producer event once, including contributions equal to zero. -/

namespace Lachesis.Backward
open Front
open FA4Causal (G Eight Half value negInf)
open Lachesis.Float (bf16 f32)
noncomputable section
variable (c : Call) (a : KLaunch)

/-- Number the contributors by key pair for Q and by subpack for K and V. -/
def labels (y : Cell) := List.range (additions c y)

def writer (y : Cell) (p : Nat) :=
  let (block,pack) := if y.x = .q then (2*p + y.i%32/16, y.h/4) else (y.i/128, 2*y.h+p)
  block + 2*c.pairs*(pack + c.packs*y.b)

def statistic (x : Buffer) (b h i : Nat) :=
  c.base x + 4*(b*c.plane x + h/4*c.stride x + 4*i + h%4)

def accumulator (y : Cell) :=
  let x := Buffer.accum y.x
  let (h,r) := if y.x = .q then (y.h/4, 4*y.i+y.h%4) else (y.h,y.i)
  let u := r%128
  let n := if y.x = Grad.q then 8192*(u/64) + 4*(u%64) + 256*(y.e/64) + 512*(y.e%64/4)
           else 4*u + 512*(y.e/4)
  c.base x + 4*(y.b*c.plane x + h*c.stride x + 16384*(r/128) + n + y.e%4)

/-! ## The actual rounded computation -/

structure Table where
  dot : Nat → Nat → Nat → Nat
  log₂ : Nat → Nat → Nat → Nat
  prob : Nat → Nat → Nat → Nat → Nat
  ds : Nat → Nat → Nat → Nat → Nat

def Widen (w z : Nat) := (AluOp.fcvt (.flt bf16) f32 1 1 .rn false false false).gives [w] z = true

def Prepared (T : Table) (b h i : Nat) : Prop :=
  let l := savedLog c a b h i
  (if l = negInf then T.log₂ b h i = 0 else G .mul [l,0x3fb8aa3b] (T.log₂ b h i)) ∧
  ∃ lane stage : Nat → Nat → Nat,
    (∀ z < 16, lane z 0 = 0 ∧ stage 0 z = lane z 8 ∧
      ∀ t < 8, ∃ o g, Widen (input c a .o b h i (8*z+t)) o ∧
        Widen (input c a .g b h i (8*z+t)) g ∧ G .fma [o,g,lane z t] (lane z (t+1))) ∧
    (∀ s < 4, ∀ z < 16, G .add [stage s (z ^^^ 2^s),stage s z] (stage (s+1) z)) ∧
    stage 4 0 = T.dot b h i

def Pair (T : Table) (b h i j : Nat) : Prop :=
  ∃ score gv neg arg p diff d,
    Eight (input c a .k b (h/8) j) (input c a .q b h i) 0 score ∧
    Eight (input c a .v b (h/8) j) (input c a .g b h i) 0 gv ∧
    G .neg [T.log₂ b h i] neg ∧ G .fma [if keep c i j then score else negInf,0x3e0293ee,neg] arg ∧
    Float.Holds .ex2 true [arg] p ∧ Half p (T.prob b h i j) ∧
    G .sub [gv,T.dot b h i] diff ∧ G .mul [p,diff] d ∧ Half d (T.ds b h i j)

def count (y : Cell) := 128 * depth c y

def term (y : Cell) (p z : Nat) : Term :=
  if y.x = .q then ⟨y.h,y.i,256*p+z⟩
  else ⟨8*y.h+4*p+z%4,firstQuery c y.i+z/4,y.i⟩

def Partial (T : Table) (y : Cell) (p w : Nat) : Prop :=
  let x := if y.x = .v then T.prob else T.ds
  ∃ r : Nat → Nat, r 0 = 0 ∧ r (count c y / 128) = w ∧
    ∀ s < count c y / 128, let atZ := fun z => term c y p (128*s+z)
                           Eight (fun z => let t := atZ z; x y.b t.h t.i t.j)
                             (fun z => operand c a y (atZ z)) (r s) (r (s+1))

def terms (y : Cell) (p : Nat) (g : Term → ℝ) :=
  ∑ z ∈ Finset.range (count c y), g (term c y p z)

def magnitude (y : Cell) (p : Nat) := f + terms c y p (weightBound c a y)

def localError (y : Cell) (p : Nat) :=
  terms c y p (productError c a y) + 80*u*depth c y*magnitude c a y p

def total (y : Cell) (g : Nat → ℝ) := ((labels c y).map g).sum

/-! ## Unordered float32 reductions -/

def add : AtomOp := .alu (.flt .add f32 1 .rn false false)
def reduce (w : Nat → Nat) (order : List Nat) := order.foldl (fun r p => add.apply r [w p]) 0

def Converts (x : Grad) (r z : Nat) := ∃ s, G .mul [Call.postScale x,r] s ∧ Half s z

def mass (y : Cell) (w : Nat → Nat) := total c y fun p => |value f32 (w p)|

def InRange (y : Cell) (w : Nat → Nat) : Prop :=
  (∀ p ∈ labels c y, (f32.ex false (w p)).fin) ∧
  (1+u)^(labels c y).length * mass c y w ≤ 2^126

/-- The actual parts give a test even when the stronger input bounds fail. -/
def Stable (y : Cell) (w : Nat → Nat) : Prop :=
  InRange c y w → ∀ π : List Nat, π.Perm (labels c y) →
    let r := reduce w π
    let s := total c y fun p => value f32 (w p)
    (f32.ex false r).fin ∧ |value f32 r - s| ≤ mass c y w * ((1+u)^π.length - 1) ∧
    ∀ z, Converts y.x r z → (bf16.ex false z).fin ∧
      |value bf16 z - gradient c a y| ≤ |post y.x*s - gradient c a y| + rounding c y * mass c y w + f

def Accurate (y : Cell) (w : Nat → Nat) : Prop :=
  Moderate c a y →
    InRange c y w ∧
    (∀ p ∈ labels c y, |value f32 (w p)| ≤ magnitude c a y p ∧
      |value f32 (w p) - terms c y p (product c a y)| ≤ localError c a y p) ∧
    ∀ π : List Nat, π.Perm (labels c y) → ∀ z, Converts y.x (reduce w π) z →
      |value bf16 z - gradient c a y| ≤ bound c a y

variable {Th E : Type} {host : HostProgram (Nat × Nat) (Option Nat × Loc)}
  (X : Exec (ids Th (Nat × Nat) (Nat × Nat) (Option Nat × Loc) host) E)

/-- One event per label, in coherence order. For each byte the only further
noninitial writer is the clearing store of launch 0 on Q. The host supplies
the initial zeros on K and V (Call.Memory.zero). -/
def Collected (y : Cell) (w : Nat → Nat) (r : Nat) : Prop :=
  ∃ ls, bytesAt a (accumulator c y) 4 = some ls ∧
    ∃ (π : List Nat) (ev : Nat → E), π.Perm (labels c y) ∧ r = reduce w π ∧
      (π.map ev).Nodup ∧ (π.map ev).Pairwise X.co ∧
      (∀ i (hi : i < π.length),
        let p := π[i]
        let e := ev p
        let before := reduce w (π.take i)
        X.ctaOf e = (1,writer c y p) ∧ X.fp e = ls.map (none, ·) ∧
        X.acc? e = some ⟨.unit,.rmw (.strong (.relaxed,.relaxed) .sys)
          (.atom add [w p] 4) none (.num before)⟩ ∧ X.wv e = .num (add.apply before [w p])) ∧
      ∀ l ∈ ls,
        let other := fun e => X.Writes e ∧ ¬X.IsInit e ∧ X.In e (none,l) ∧ e ∉ π.map ev
        if y.x = .q then ∃ z, other z ∧ X.wv z = .num 0 ∧ (X.ctaOf z).1 = 0 ∧
            (∀ e, other e → e = z) ∧ ∀ e ∈ π.map ev, X.co z e
        else ∀ e, ¬other e

def Confined : Prop :=
  (∀ w l r, X.rf w l r → X.obj r = false → X.wv w ≠ .leftover) ∧
  ∀ e l, X.Writes e → ¬X.IsInit e → X.In e l → X.space l = .global →
    ∃ x : Buffer, x.input = false ∧ ∃ b < c.bytes x, ∃ loc,
      a.allocLoc 1 (c.base x+b) = some loc ∧ l = (none,loc)

def Statistics (T : Table) : Prop :=
  ∀ b < c.batch, ∀ h < c.channels .q, ∀ i < c.queries,
    Prepared c a T b h i ∧
    Final a X (statistic c .dot b h i) 4 (T.dot b h i) ∧
    Final a X (statistic c .log₂ b h i) 4 (T.log₂ b h i) ∧
    ∀ j < c.padded .k, firstQuery c j ≤ i → Pair c a T b h i j

def GradientWord (T : Table) (y : Cell) : Prop :=
  unscaled c a y = total c y (fun p => terms c y p (product c a y)) ∧
  ∃ w r z, (∀ p ∈ labels c y, Partial c a T y p (w p)) ∧ Collected c a X y w r ∧
    Final a X (accumulator c y) 4 r ∧ Converts y.x r z ∧
    Final a X (c.matrix (.result y.x) y.b y.h y.i y.e) 2 z ∧
    Stable c a y w ∧ Accurate c a y w

/-- Establish the confinement clause even on prefixes. On completion use the
per-word accounting to derive the caller's bound for the observed permutation. -/
def Accounted (texts : List String) : Prop :=
  ∀ ds, texts.mapM (decodeKernelText · (dependent := true)) = .ok ds →
    ∀ S : Launches, Contract S ds → S.Admits ds →
    ∀ runs, S.prog.Issued runs → ∀ (E : Type) (X : Exec _ E), S.prog.Executes runs X → X.Admitted →
    ∀ c a m q k v, S.launches = [a,m,q,k,v] → Invocation c a m q k v →
      Confined c a.ℓ X ∧ (S.prog.Complete runs → ∃ T, Statistics c a.ℓ X T ∧
        ∀ y : Cell, y.Valid c → GradientWord c a.ℓ X T y)

end
end Lachesis.Backward
