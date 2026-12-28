import Kernels.FA4Backward.Contract
import Kernels.FA4Causal.Exact
import Proofs.Kit.Value.Final

/-! # Backward accuracy, one output word at a time

Each returned word is within `bound` of the exact gradient when the rows it uses
satisfy `Moderate`. Both functions use only the input tensors, including the saved
natural log-sum-exp and forward output. See algorithm.md for the formulas. -/

namespace Lachesis.Backward
open Front
open FA4Causal (value charge)
open Lachesis.Float (bf16 f32)
noncomputable section

structure Cell where
  x : Grad
  b : Nat
  h : Nat
  i : Nat
  e : Nat

variable (c : Call) (a : KLaunch)

def Cell.Valid (y : Cell) : Prop :=
  y.b < c.batch ∧ y.h < c.channels y.x ∧ y.i < c.rows y.x ∧ y.e < 128

def input (x : Buffer) (b h i e : Nat) :=
  if (x = .k ∨ x = .v) ∧ c.keys ≤ i then 0 else
  (a.word (c.matrix x b h i (e/2*2))).field (e%2*2) 2

def keep (i j : Nat) : Bool := decide (j < c.keys ∧ j+c.queries ≤ i+c.keys)

def savedLog (b h i : Nat) := a.word (c.base .lse + 4*((b*c.channels .q+h)*c.queries+i))

/-- A query head, a query position and a key position in the selected batch. -/
structure Term where
  h : Nat
  i : Nat
  j : Nat

def operand (y : Cell) (t : Term) := match y.x with
  | .q => input c a .k y.b (t.h/8) t.j y.e
  | .k => input c a .q y.b t.h t.i y.e
  | .v => input c a .g y.b t.h t.i y.e

/-! ## Real attention and its derivative, independent of tiling -/

def number (x : Buffer) (b h i e : Nat) := value bf16 (input c a x b h i e)

def scale₂ := value f32 0x3e0293ee
def scale (x : Grad) : ℝ := if x = .v then 1 else scale₂ * Real.log 2

def weight (b h i j : Nat) : ℝ :=
  if keep c i j then 2 ^ (scale₂ * ∑ e ∈ Finset.range 128,
    number c a .q b h i e * number c a .k b (h/8) j e) else 0

def normalizer (b h i : Nat) := ∑ j ∈ Finset.range c.keys, weight c a b h i j
def probability (b h i j : Nat) := weight c a b h i j / normalizer c a b h i

def output (b h i e : Nat) :=
  ∑ j ∈ Finset.range c.keys, probability c a b h i j * number c a .v b (h/8) j e

def tangent (b h i j : Nat) :=
  ∑ e ∈ Finset.range 128, number c a .g b h i e * (number c a .v b (h/8) j e - output c a b h i e)

def factor (y : Cell) (t : Term) :=
  probability c a y.b t.h t.i t.j *
    (if y.x = .v then 1 else tangent c a y.b t.h t.i t.j)

def product (y : Cell) (t : Term) := factor c a y t * value bf16 (operand c a y t)

def sumPairs (y : Cell) (g : Term → ℝ) :=
  if y.x = .q then ∑ j ∈ Finset.range c.keys, g ⟨y.h,y.i,j⟩
  else ∑ h ∈ Finset.range 8, ∑ i ∈ Finset.range c.queries, g ⟨8*y.h+h,i,y.i⟩

def unscaled (y : Cell) := sumPairs c y (product c a y)
def gradient (y : Cell) := scale y.x * unscaled c a y

/-! ## Sufficient input conditions and forward error -/

def u : ℝ := 1 / 2^24
def v : ℝ := 1 / 2^8
def f : ℝ := 1 / 2^126

def size (x y : Nat → ℝ) := max f (∑ e ∈ Finset.range 128, charge (x e) * charge (y e))
def logZ (b h i : Nat) := Real.log (normalizer c a b h i) / Real.log 2

/-- Error budget in base two, from the saved natural logarithm L. It pays
for the error in L, the rounded conversion factor and the multiplication. -/
def logError (b h i : Nat) :=
  let l := value f32 (savedLog c a b h i)
  let z := Real.log (normalizer c a b h i)
  let m := value f32 0x3fb8aa3b
  m * |l - z| + |m - 1 / Real.log 2| * |z| + u * m * |l| + 1 / 2^150

/-- The first query position processed with key j, including masked neighbours
whose products must still be finite. -/
def firstQuery (j : Nat) := 32 * ((256*(j/256) + c.queries - c.keys) / 32)

def Relevant (y : Cell) (t : Term) : Prop :=
  t.i < c.queries ∧ t.j < c.keys ∧ firstQuery c t.j ≤ t.i ∧
    (if y.x = .q then t.h = y.h ∧ t.i = y.i else t.h/8 = y.h ∧ t.j = y.i)

def Small (x : Buffer) (b h i : Nat) (m : ℝ) : Prop :=
  ∀ e < 128, (bf16.ex false (input c a x b h i e)).fin ∧ |number c a x b h i e| ≤ m

/-- Only this batch and head. Q uses one query row. K and V use the eight
query heads sharing this key head, starting at the first contributing row.
The V result uses no saved O or V values. -/
def Moderate (y : Cell) : Prop :=
  ∀ t, Relevant c y t →
    let b := y.b
    let h := t.h
    let i := t.i
    let l := savedLog c a b h i
    let finiteLog := (f32.ex false l).fin ∧ |value f32 l| ≤ 2^126
    Small c a .q b h i (2^16) ∧ Small c a .k b (h/8) t.j (2^16) ∧
    (if y.x = .v then
       (bf16.ex false (input c a .g b h i y.e)).fin ∧ |number c a .g b h i y.e| ≤ 8
     else Small c a .g b h i 8 ∧ Small c a .o b h i 8 ∧ Small c a .v b (h/8) t.j 8) ∧
    (if keep c i t.j then
       finiteLog ∧ logError c a b h i ≤ 1/4 ∧
       ∀ j < c.keys, keep c i j →
         Small c a .k b (h/8) j (2^16) ∧ (y.x ≠ .v → Small c a .v b (h/8) j 8) ∧
         scale₂ * size (number c a .q b h i) (number c a .k b (h/8) j) ≤ 1024
     else l = 0xff800000 ∨ finiteLog)

/-- Error of the rounded P or H factor, allowing errors in both saved tensors. -/
def allowance (y : Cell) (t : Term) : ℝ :=
  if keep c t.i t.j then
    let b := y.b
    let h := t.h
    let i := t.i
    let j := t.j
    let p := probability c a b h i j
    let d := logError c a b h i +
      86*u*max 1 (scale₂ * size (number c a .q b h i) (number c a .k b (h/8) j)) + u*|logZ c a b h i|
    let ε := p*((1+6*u)*2^d - 1) + 2*f
    let g := number c a .g b h i
    let o := number c a .o b h i
    let B := 80*u*size g (number c a .v b (h/8) j) + 13*u*size g o +
      (∑ e ∈ Finset.range 128, |g e| * |o e - output c a b h i e|) + f
    let F := (1+v)*(1+u)^2
    let r := |tangent c a b h i j|
    if y.x = .v then (1+v)*ε + v*p + f else F*(ε*r + (p+ε)*B) + (F-1)*p*r + 8*f
  else 0

/-- Numbers of rounded additions and of 128-term products per addend. -/
def additions (y : Cell) :=
  if y.x = .q then (min c.keys (32*(y.i/32+1) + c.keys - c.queries) + 255) / 256 else 2

def depth (y : Cell) := if y.x = .q then 2 else (c.queries - firstQuery c y.i) / 32

def weightBound (y : Cell) (t : Term) :=
  if keep c t.i t.j then
    (|factor c a y t| + allowance c a y t + f) * charge (value bf16 (operand c a y t))
  else 0

def productError (y : Cell) (t : Term) :=
  allowance c a y t * |value bf16 (operand c a y t)|

def post (x : Grad) := value f32 (Call.postScale x)
def rounding (y : Cell) := |post y.x| * ((1+u)^(additions c y+1)*(1+v) - 1)

/-- Absolute error, independent of the order of additions. -/
def bound (y : Cell) :=
  let J := additions c y * f + sumPairs c y (weightBound c a y)
  let D := sumPairs c y (productError c a y) + 80*u*depth c y*J
  |post y.x - scale y.x| * |unscaled c a y| + |post y.x| * D + rounding c y * J + f

variable {Th E : Type} {host : HostProgram (Nat × Nat) (Option Nat × Loc)}
  (X : Exec (ids Th (Nat × Nat) (Nat × Nat) (Option Nat × Loc) host) E)

def Final (addr n z : Nat) : Prop :=
  ∃ ls, bytesAt a addr n = some ls ∧ ∀ w, Ends X (ls.map (none, ·)) w ↔ w = z

/-- Each output word of a completed call is within the input bound of the
exact attention gradient whenever its own input rows meet the size tests. -/
def Results (texts : List String) : Prop :=
  ∀ ds, texts.mapM (decodeKernelText · (dependent := true)) = .ok ds →
    ∀ S : Launches, Contract S ds → S.Admits ds →
    ∀ runs, S.prog.Issued runs → S.prog.Complete runs →
    ∀ (E : Type) (X : Exec _ E), S.prog.Executes runs X → X.Admitted →
    ∀ c a m q k v, S.launches = [a,m,q,k,v] → Invocation c a m q k v →
    ∀ y : Cell, y.Valid c → ∃ z, Final a.ℓ X (c.matrix (.result y.x) y.b y.h y.i y.e) 2 z ∧
      (Moderate c a.ℓ y → (bf16.ex false z).fin ∧
        |value bf16 z - gradient c a.ℓ y| ≤ bound c a.ℓ y)

end
end Lachesis.Backward
