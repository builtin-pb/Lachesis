import Kernels.SpeculativeTree.Contract
import Proofs.Exist.Launches
import Proofs.Kit.Value.Final
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # One call for one request emits a stopped sequence

The walk and scan below are functions of a tree and the tests made with
its random numbers. The same functions serve the word-level result and
the independent-uniform experiment. See host.md for the rounding budget. -/

namespace Lachesis.SpeculativeTree
open Front
open Lachesis.Float (f32)

/-- One PTX scalar result. Unspecified NaNs may use the model's representative
here. Only comparisons, arithmetic and max with +0 consume such results.
The rejected word is copied from the original input, including its payload. -/
def fp (op : Float.Arith) (a b : Nat) :=
  (AluOp.flt op f32 1 .rn false false).apply [a,b]

local infixl:65 " ⊕ₛ " => fp Float.Arith.add

def below (a b : Nat) := (f32.ex false a).cmp (f32.ex false b) == some .lt

/-- What is observed of the coins. A walk test uses the *parent* column.
The last coin multiplies the residual total once. -/
structure Coins where
  test : Nat → Nat → Bool
  scale : Nat → Nat

def supplied (x : Batch) (b : Nat) : Coins :=
  ⟨fun p => below (x.coin b p), fun total => fp .mul total (x.coin b x.nodes)⟩

/-- The accepted child and all the token ids rejected before it, or the
whole list of rejects. Even a zero is added before checking positivity. -/
def tryChildren (t : Tree) (single acc : Nat) (u : Coins) (p : Nat) :
    Nat → List Nat → List Nat × Option Nat
  | _, [] => ([], none)
  | a, i :: is =>
    let z := t.token i
    let q := t.prob p z
    let s := a ⊕ₛ q
    if below 0 q && (u.test p (fp .div s acc) || !below q single) then ([], some i)
    else
      let (rest, child) := tryChildren t single acc u p s is
      (z :: rest, child)

structure Walk where
  accepted : List Nat
  rejected : List (Nat × Nat)
  stop : Nat

/-- Start with depth - 1 accept slots. At the cap no child is tested. -/
def walk (t : Tree) (single acc : Nat) (u : Coins) : Nat → Nat → Walk
  | 0, p => ⟨[], [], p⟩
  | d+1, p =>
    let (zs, child) := tryChildren t single acc u p 0 (t.children p)
    let marks := zs.map (p, ·)
    match child with
    | none => ⟨[], marks, p⟩
    | some i =>
      let w := walk t single acc u d i
      ⟨i :: w.accepted, marks ++ w.rejected, w.stop⟩

/-- No mark at the stopped node on a full path. Otherwise these are
exactly the words copied there over zeros_like. Pad the last vector group. -/
def residual (t : Tree) (w : Walk) (v z : Nat) : Nat :=
  if z < v then
    let q := t.prob w.stop z
    let r := if (w.stop,z) ∈ w.rejected then q else 0
    fp (.pick true false 2) (fp .sub q r) 0
  else 0

/-! CUB's balanced warp reduction and FlashInfer's Blelloch scan.
Sampler.Trees.Running uses flush-to-zero comparisons. Here even a positive
subnormal participates. The reduction pairs the four terms, the scan
takes them in sequence. -/

/-- Balanced sum of 2^h consecutive values, starting at a. -/
def balanced (f : Nat → Nat) : Nat → Nat → Nat
  | 0, a => f a
  | h+1, a => balanced f h a ⊕ₛ balanced f h (a + 2^h)

/-- On descent add a whole left subtree only when taking its right sibling.
The incoming partial sum is the one already held by the parent. -/
def exclusive (f : Nat → Nat) (i : Nat) : Nat → Nat → Nat → Nat
  | 0, _, s => s
  | h+1, a, s =>
    if i < a + 2^h then exclusive f i h a s
    else exclusive f i h (a + 2^h) (s ⊕ₛ balanced f h a)

def sequential (f : Nat → Nat) (n : Nat) :=
  (List.range n).foldl (fun s i => s ⊕ₛ f i) 0

def chunkSum (r : Nat → Nat) (c : Nat) : Nat :=
  sequential (fun w => balanced r 7 (4096*c + 128*w)) 32

def chunkMax (r : Nat → Nat) (c : Nat) : Nat :=
  ((List.range' (4096*c) 4096).reverse.find? fun z => below 0 (r z)).getD (2^32 - 1)

/-- Inclusive prefix at token z in its chunk, before the earlier chunks
are added. The two scans operate on different sets of 32 values. -/
def inclusive (r : Nat → Nat) (z : Nat) : Nat :=
  let start := 4096 * (z / 4096)
  let partialSum := fun t n => sequential (fun i => r (start + 4*t + i)) n
  let four := fun t => partialSum t 4
  let warp := fun w => balanced four 5 (32*w)
  let t := z / 4 % 1024
  let lanes := exclusive four t 5 (32*(t/32)) 0
  let warps := exclusive warp (t/32) 5 0 0
  lanes ⊕ₛ warps ⊕ₛ partialSum t (z%4 + 1)

/-- First strict crossing in the first crossing chunk. If none, the
largest positive id *through that chunk*, or through the entire vocabulary
when no chunk crosses. The empty residual gives v - 1. -/
def draw (r : Nat → Nat) (v : Nat) (u : Coins) : Nat :=
  let m := (v + 4095) / 4096
  let totals := (List.range m).scanl (fun a c => a ⊕ₛ chunkSum r c) 0
  let before := fun (c : Nat) => totals[c]?.getD 0
  let y := u.scale (before m)
  let last := fun n => ((List.range n).reverse.find? fun z => below 0 (r z)).getD (v - 1)
  match (List.range m).find? (fun c => below y (before (c+1))) with
  | none => last v
  | some c =>
    let stop := min v (4096*(c+1))
    ((List.range' (4096*c) (stop - 4096*c)).find? fun z =>
      below 0 (r z) && below y (before c ⊕ₛ inclusive r z)).getD (last stop)

/-- The root is already in the context. The final entry is the bonus
or the replacement at the first miss. -/
def emitted (x : Batch) (b : Nat) (u : Coins) : List Nat :=
  let t := x.tree b
  let w := walk t x.single x.acc u (x.depth - 1) 0
  w.accepted.map t.token ++ [draw (residual t w x.vocab) x.vocab u]

/-! ## The complete set of global stores -/

/-- Launch within this call, linear block and thread, view, element, bits. -/
structure Store where
  stage : Nat
  block : Nat
  thread : Nat
  tensor : Tensor
  index : Nat
  value : Nat

/-- Per-request prediction words in path order, indices, count, rejected
words, all three metadata fields and every active slot of both sum planes
and the maxima. Repeated rejected ids can cause repeated identical stores. -/
def stores (x : Batch) (b : Nat) : List Store :=
  let t := x.tree b
  let u := supplied x b
  let w := walk t x.single x.acc u (x.depth - 1) 0
  let r := residual t w x.vocab
  let a := w.accepted.length
  let h := x.row b w.stop
  let put := fun z i y => Store.mk 0 (b/32) (b%32) z i y
  let ids := (0 :: w.accepted).map (x.row b)
  let preds := (ids.zip (emitted x b u)).zipIdx.map fun ((i,z),j) =>
    if j = a then Store.mk 2 b 0 .predict i z else put .predict i z
  let path := ids.zipIdx.map fun (i,j) => put .path (b*x.depth+j) i
  let marks := w.rejected.map fun (p,z) => put .draft (x.cell b p z) (t.prob p z)
  let chunks := (List.range x.chunks).flatMap fun c =>
    let i := b*x.chunks + c
    let sum := chunkSum r c
    [Store.mk 1 i 0 .sums i sum, Store.mk 1 i 0 .sums (x.size*x.chunks+i) sum,
     Store.mk 1 i 0 .valid i (chunkMax r c)]
  preds ++ path ++ marks ++ [put .count b a, put .metadata (3*b) (h*x.vocab),
    put .metadata (3*b+1) a, put .metadata (3*b+2) h] ++ chunks

section
variable {S : Launches} {E : Type}
  (X : Exec (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host) E)

/-- Identify the actual writer and all bytes of a store under the
stream's mapping, even for views of a packed buffer. -/
def Writes (x : Batch) (j : Nat) (w : Store) (e : E) : Prop :=
  X.Writes e ∧ X.IsThread e ∧ X.wv e = .num w.value ∧
  ∃ t : S.Thread, X.thOf e = some t ∧ t.1.val = 3*j+w.stage ∧
    t.2.1.val = w.block ∧ t.2.2.val = w.thread ∧
    ∃ ls, bytesAt S.launches[t.1].ℓ (x.addr w.tensor w.index) w.tensor.width = some ls ∧
      X.fp e = ls.map (fun l => S.host.mapped.getD (fun a => (a,0)) (some t.1.val,l) |>.1)

/-- Every issued global store is specified. In a complete run there is
a store of every specified word. Other words retain their prior contents. -/
def Outputs (n : Nat) (calls : Nat → Batch) (done : Prop) : Prop :=
  (∀ e, X.Writes e → ¬X.IsInit e → (∃ l, X.In e l ∧ X.space l = .global) →
    ∃ j < n, ∃ b < (calls j).size, ∃ w ∈ stores (calls j) b, Writes X (calls j) j w e) ∧
  (done → ∀ j < n, ∀ b < (calls j).size, ∀ w ∈ stores (calls j) b, ∃ e, Writes X (calls j) j w e)

end

/-! ## Distribution of a complete list, including its length -/
noncomputable section
open MeasureTheory
open scoped Classical

def value (w : Nat) : ℝ := (f32.ex false w).toRat

/-- Use independent, continuous uniforms in [0,1), one per node and one
for the final draw. Input quantization is separate. The final product
still rounds to nearest even, by the model's rounding of a real number. -/
def uniforms (n : Nat) : Measure (Fin (n+1) → ℝ) :=
  Measure.pi fun _ : Fin (n+1) => volume.restrict (Set.Ico (0 : ℝ) 1)

def ideal {n : Nat} (u : Fin (n+1) → ℝ) : Coins where
  test p cut := if h : p < n then decide (u ⟨p, Nat.lt_succ_of_lt h⟩ < value cut) else false
  scale total := sInf {w | Float.Rounds f32 (value total * u (Fin.last n)) w}

def mass (t : Tree) (v p : Nat) := ∑ z ∈ Finset.range v, value (t.prob p z)

/-- Sequential target sampling, with the same stopping rule. Draw from
the given row normalized over the vocabulary. A matching edge continues
with its child's own row. A missing edge ends the list immediately. -/
def target (t : Tree) (v : Nat) : Nat → Nat → Set (List Nat) → ℝ
  | 0, _, A => if [] ∈ A then 1 else 0
  | d+1, p, A =>
    ∑ z ∈ Finset.range v, value (t.prob p z) / mass t v p *
      match (t.children p).find? (fun i => t.token i == z) with
      | none => if [z] ∈ A then 1 else 0
      | some i => target t v d i {zs | z :: zs ∈ A}

/-- The three sampling theorems below use these numerical and draft conditions.
K may always be the vocabulary size. δ charges deviations from unit mass
before the sampler. -/
structure Sampling (x : Batch) (b K : Nat) (δ : ℝ) : Prop where
  unit : x.single = 0x3f800000 ∧ x.acc = 0x3f800000
  distinct : ∀ p < x.nodes, (((x.tree b).children p).map (x.tree b).token).Nodup
  probabilities : ∀ p < x.nodes, ∀ z < x.vocab,
    let q := (x.tree b).prob p z
    (f32.ex false q).fin ∧ 0 ≤ value q
  normalized : ∀ p < x.nodes, |mass (x.tree b) x.vocab p - 1| ≤ δ
  small : δ ≤ 1/2
  support : ∀ p < x.nodes, ((Finset.range x.vocab).filter
    (fun z => 0 < value ((x.tree b).prob p z))).card ≤ K

/-- At position i the emitted token z has zero weight in the row that
predicted it. This includes the final draw from the stopped node. -/
def zeroAt (x : Batch) (b : Nat) (u : Coins) (i z : Nat) : Prop :=
  let t := x.tree b
  let w := walk t x.single x.acc u (x.depth - 1) 0
  (emitted x b u)[i]? = some z ∧
    ∃ p, (0 :: w.accepted)[i]? = some p ∧ value (t.prob p z) = 0

/-- At most nodes - 1 sibling additions along a path, and at most
min(depth - 1, nodes - 1) rows where a child is tested. -/
def walkBudget (x : Batch) (δ : ℝ) : ℝ :=
  (min (x.depth - 1) (x.nodes - 1) : Nat) * δ + ((x.nodes - 1 : Nat) : ℝ) / 2^24

/-- Charge shared scan errors once per affected interval of cuts.
A full row gets half the support term. Earlier possible stops increase
that coefficient up to 1 - 2^(-d) for a list of length at most d. -/
def budget (x : Batch) (K : Nat) (δ : ℝ) : ℝ :=
  let d := min x.depth x.nodes
  let support := (K : ℝ) / 2^24
  walkBudget x δ + min support (δ + (1 - (1/2 : ℝ)^d) * support) +
    ((min K 4096 + min K 1024 + 3 * x.chunks + 166 : Nat) : ℝ) / 2^24


end
end Lachesis.SpeculativeTree
