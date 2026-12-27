import Kernels.MoeDispatch.Contract

/-! # What reaches a GPU, even when the next call reuses the same addresses -/
namespace Lachesis.Dispatch
open Front
open Lachesis.Float (bf16 f32)

/-- Read the ID from the very bytes sent as payload 2. Invalid IDs have no owner. -/
def owner (a : Calls) (j r i k : Nat) : Option Nat :=
  let id := ((List.range 4).map fun b =>
    (a.data (localMem j r 2) (32 * i + 4 * k + b)).val * 256^b).sum
  if id < 256 then some (id / 32) else none

def visits (a : Calls) (j r i q : Nat) : Prop := ∃ k < 8, owner a j r i k = some q

/-- The first lane for a destination holds both map entries. -/
def first (a : Calls) (j r i k : Nat) : Prop :=
  (owner a j r i k).isSome ∧ ∀ l < k, owner a j r i l ≠ owner a j r i k

/-- Byte offset in the expert tensor and in the return area for ticket t. -/
def returnRow (a : Calls) (j r t : Nat) := (r * a.slots j + t) * rowBytes

/-- One column in combine.ptx. In compact route order widen the BF16 inputs,
padding with positive zero. Up to two sources use one addition (164–273).
For three through eight, add adjacent pairs in a balanced tree (319–784).
Each addition rounds to nearest with flush-to-zero. The model chooses NaN bits. -/
def combineSum (xs : List Nat) (v : Nat) : Prop :=
  let widen := fun k x => (AluOp.fcvt (.flt bf16) f32 1 1 .rn false false false).gives [xs.getD k 0] x = true
  let add := fun x y z => (AluOp.flt .add f32 1 .rn true false).gives [x, y] z = true
  let pair := fun k z => ∃ x y, widen k x ∧ widen (k+1) y ∧ add x y z
  if xs.length ≤ 2 then pair 0 v else
    ∃ p q r s l h, pair 0 p ∧ pair 2 q ∧ pair 4 r ∧ pair 6 s ∧
      add p q l ∧ add r s h ∧ add l h v

def byte (m b : Nat) : Option Nat × Loc := (none, .heap m b)

variable {Th E : Type} {host : HostProgram (Nat × Nat) (Option Nat × Loc)}
  (X : Exec (ids Th (Nat × Nat) (Nat × Nat) (Option Nat × Loc) host) E)

/-- A byte's value in a write, including its position within the access. -/
def puts (e : E) (m off v : Nat) : Prop :=
  X.Writes e ∧ ∃ i, (X.fp e)[i]? = some (byte m off) ∧ (X.wv e).part 8 i = some v

/-- The last write among the calls through j, by coherence on each byte. -/
def leaves (j m off v : Nat) : Prop :=
  ∀ b < 4, ∃ e, puts X e m (off + b) (bits v (8*b) 8) ∧
    (X.IsInit e ∨ X.launchAt e < 48 * (j+1)) ∧
    ∀ f, X.In f (byte m (off + b)) → (X.IsInit f ∨ X.launchAt f < 48 * (j+1)) → ¬X.co e f

/-- This launch supplied the word that remains at the end of its call. -/
def word (k m off v : Nat) : Prop :=
  leaves X (k / 48) m off v ∧
  ∀ b < 4, ∃ e, ¬X.IsInit e ∧ X.launchAt e = k ∧ puts X e m (off + b) (bits v (8*b) 8)

/-- A single dispatch writer of this byte in the entire call. The local
consumer actually reads that write. Its coordinates identify the sending token. -/
def delivered (j r i q off v : Nat) : Prop :=
  let l := byte q off
  ∃ e, X.ctaOf e = (launch j 1 r, i) ∧ ¬X.IsInit e ∧ puts X e q off v ∧
    (∀ f, X.Writes f → X.In f l → ¬X.IsInit f →
       (∃ s < 8, X.launchAt f = launch j 1 s) → f = e) ∧
    ∃ u, X.launchAt u = launch j 3 q ∧ X.rf e l u ∧ X.Cause e u

/-- A run chooses a permutation for each source/destination pair.
All four payloads and both maps have to agree on it. -/
structure Round (a : Calls) (j : Nat) (count : Nat → Nat → Nat)
    (slot : Nat → Nat → Nat → Nat) : Prop where
  bound : ∀ r < 8, ∀ q < 8, count r q ≤ a.rows j r
  into : ∀ r < 8, ∀ q < 8, ∀ i < a.rows j r, visits a j r i q → slot r q i < count r q
  onto : ∀ r < 8, ∀ q < 8, ∀ t < count r q,
    ∃! i, i < a.rows j r ∧ visits a j r i q ∧ slot r q i = t
  maps : ∀ r < 8, ∀ i < a.rows j r, ∀ k < 8,
    let off := 32*i + 4*k
    let pair := fun q t => word X (launch j 1 r) r (At.ranks + off) q ∧
      word X (launch j 1 r) r (At.indices a.capacity + off) t
    (first a j r i k → ∃ q, owner a j r i k = some q ∧ pair q (slot r q i)) ∧
    (¬first a j r i k → pair (2^32 - 1) (2^32 - 1))
  counts : ∀ r < 8, leaves X j r At.done (a.rows j r) ∧ ∀ q < 8,
    leaves X j r (At.sent q) (count r q) ∧
    word X (launch j 1 r) q (At.received (a.before+j) r) (count r q)
  payloads : ∀ r < 8, ∀ q < 8, ∀ i < a.rows j r, visits a j r i q →
    ∀ p < 4, ∀ b < width p,
      delivered X j r i q (At.array a.capacity (a.slots j) p +
        (r * a.slots j + slot r q i) * width p + b)
        (a.data (localMem j r p) (i * width p + b)).val
  /-- The return reader takes every byte of the corresponding expert row
  from this call, before the same area can be used for another one. -/
  returned : ∀ r < 8, ∀ q < 8, ∀ i < a.rows j r, visits a j r i q → ∀ b < rowBytes,
    let off := returnRow a j r (slot r q i) + b
    let addr := At.contributions a.capacity + off
    ∃ e u, ¬X.IsInit e ∧ X.launchAt e = launch j (if a.direct j q then 3 else 4) q ∧
      puts X e q addr (a.data (localMem j q 4) off).val ∧ X.ctaOf u = (launch j 5 r, i) ∧
      X.rf e (byte q addr) u ∧ X.Cause e u
  /-- Block i is the sole writer of every byte of output row i. Use the
  very rows in returned, once per destination in first-lane order. Each
  cvt.rn.bf16x2.f32 takes the high column first (278–293, 881–896). -/
  combined : ∀ r < 8, ∀ i < a.rows j r,
    let ranks := ((List.range 8).filterMap (owner a j r i)).eraseDups
    let inputs := fun b => ranks.map fun q =>
      let off := returnRow a j r (slot r q i) + b
      let data := a.data (localMem j q 4)
      (data off).val + 256 * (data (off+1)).val
    ∀ w < rowBytes / 4, ∃ lo hi v,
      combineSum (inputs (4*w)) lo ∧ combineSum (inputs (4*w+2)) hi ∧
      (AluOp.fcvt (.flt f32) bf16 2 1 .rn false false false).gives [hi, lo] v ∧
      ∀ b < 4, let off := i * rowBytes + 4*w + b
               let m := localMem j r 6
               ∃ e, ¬X.IsInit e ∧ X.ctaOf e = (launch j 5 r, i) ∧
                 puts X e m off (bits v (8*b) 8) ∧
                 ∀ f, ¬X.IsInit f → X.Writes f → X.In f (byte m off) → f = e
  padding : ∀ q < 8, ∀ r < 8, ∀ t, count r q ≤ t → t < a.slots j → ∀ k < 8,
    word X (launch j 2 q) q (At.array a.capacity (a.slots j) 2 +
      32 * (r * a.slots j + t) + 4*k) (2^32 - 1)
  /-- No other dispatch write, in particular no extra copy in a padding row. -/
  sent : ∀ r < 8, ∀ e, ¬X.IsInit e → X.launchAt e = launch j 1 r → X.Writes e →
    ∀ q off, X.In e (byte q off) → q < 8 ∧
      ((q = r ∧ ((4 ≤ off ∧ off < 40) ∨
        ∃ base ∈ [At.ranks, At.indices a.capacity], base ≤ off ∧ off < base + 32 * a.rows j r)) ∨
       (∃ base ∈ [At.dispatch r, At.received (a.before+j) r], base ≤ off ∧ off < base + 4) ∨
       ∃ p < 4, let start := At.array a.capacity (a.slots j) p + r * a.slots j * width p
                start ≤ off ∧ off < start + count r q * width p)
  again : ∀ q < 8, ∀ w ∈ ready a.capacity (a.before+j+1), leaves X j q w.1 w.2

structure Output (a : Calls) : Prop where
  rounds : ∀ j < a.count, ∃ count slot, Round X a j count slot
  only : ∀ e l, X.Writes e → ¬X.IsInit e → X.In e l → X.space l = .global →
    (∃ q < 8, ∃ b < At.size a.capacity, l = byte q b) ∨
    ∃ j < a.count, ∃ r < 8, ∃ p ∈ [5,6], ∃ b < a.tensorSize j r p, l = byte (localMem j r p) b

/-- Every complete admitted execution of every call sequence. -/
def Results (texts : List String) : Prop :=
  ∀ ds, texts.mapM (decodeKernelText · (dependent := true)) = .ok ds →
    ∀ a : Calls, a.Valid → ∀ S, S = a.program ds → S.Admits ds →
    ∀ runs, S.prog.Runs runs → S.prog.Complete runs → ∀ (E : Type) (G : Exec _ E),
      S.prog.Executes runs G → G.Admitted → Output G a

end Lachesis.Dispatch
