import Kernels.FA4SplitContext.Schedule
import Kernels.FA4Causal.Exact

/-! # The caller's view of a single packed context chunk

The split count is the value written by the first grid. The reference answer
includes every key of the request and has no split parameter. Only the bound
depends on the longest piece. All guarantees other than numerical accuracy
hold even on exceptional data. -/

namespace Lachesis.FA4SplitContext
open Front
open Lachesis.Float (bf16 f32)
open FA4Causal (value charge greatest)

namespace Call
variable (c : Call)

/-- Physical element indices, with the split axis outermost in each tensor. -/
def vector (r h e s : Nat) := ((s * c.queries + r) * 16 + h) * 128 + e
def logIndex (r h s : Nat) := (16 * s + h) * c.queries + r

end Call

noncomputable section
variable (c : Call) (k : KLaunch)

/-- Initial bf16 words of the three caller tensors, including V's row gaps. -/
def input (x : Buffer) (r h e : Nat) :=
  (k.word (c.row x r h + 4 * (e / 2))).field (2 * (e % 2)) 2

def number (x : Buffer) (r h e : Nat) := value bf16 (input c k x r h e)

/-- The selected head, its one Q row, and only its own request's K and V.
No condition on padding, other queries, heads or requests. -/
def Moderate (b i h : Nat) : Prop :=
  ∀ x ∈ [Buffer.q, .k, .v], ∀ j < (if x = .q then 1 else c.nk b),
    ∀ e < (if x = .v then 128 else 192),
      let r := if x = .q then c.q b + i else c.k b + j
      (bf16.ex false (input c k x r h e)).fin ∧
        |number c k x r h e| ≤ if x = .v then 2^15 else 2^16

/-- Largest scaled sum of charged product magnitudes in the row. -/
def size (b i h : Nat) : ℝ :=
  greatest (c.nk b) fun j => value f32 (k.arg 12) * max (1 / 2^126)
    (∑ d ∈ Finset.range 192, charge (number c k .q (c.q b+i) h d) *
      charge (number c k .k (c.k b+j) h d))

def weight (b i h j : Nat) : ℝ :=
  2 ^ (value f32 (k.arg 12) * ∑ d ∈ Finset.range 192,
    number c k .q (c.q b+i) h d * number c k .k (c.k b+j) h d)

/-- B is the largest number of 64-key blocks in a piece. A averages
magnitudes with the same exact weights as O. L uses natural logarithms. -/
def Close (b i h e d o l : Nat) : Prop :=
  let J := Finset.range (c.nk b)
  let Z := ∑ j ∈ J, weight c k b i h j
  let V := fun j => number c k .v (c.k b+j) h e
  let O := (∑ j ∈ J, weight c k b i h j * V j) / Z
  let A := (∑ j ∈ J, weight c k b i h j * |V j|) / Z
  let M := max (1 / 2^104) (greatest (c.nk b) fun j => |V j|)
  let L := Real.log Z
  let B : ℝ := c.width b d
  let κ := size c k b i h
  κ ≤ 2^10 →
    (bf16.ex false o).fin ∧ (f32.ex false l).fin ∧
    |value bf16 o - O| ≤ (17/2^11 + B/2^18 + 7*κ/2^19 + (d : ℝ)/2^23)*A +
      3*B/2^24*M + 1/2^134 ∧
    |value f32 l - L| ≤ 1/2^15 + B/2^20 + 7*κ/2^20 + |L|/2^22

end

section
variable {Th E : Type} {host : HostProgram (Nat × Nat) (Option Nat × Loc)}
  (c : Call) (k : KLaunch) (X : Exec (ids Th (Nat × Nat) (Nat × Nat) (Option Nat × Loc) host) E)

def AtByte (a : Nat) (l : Option Nat × Loc) : Prop :=
  ∃ u, k.allocLoc 1 a = some u ∧ l = (none, u)

/-- Every byte in this word has exactly one non-initial write, by the indicated
launch and block. At the end the word holds v and no other value. -/
def Once (who : Nat × Nat) (a n v : Nat) : Prop :=
  ∃ ls, bytesAt k a n = some ls ∧ (∀ y, Ends X (ls.map (none, ·)) y ↔ y = v) ∧
    ∀ l ∈ ls, ∃ w, X.Writes w ∧ ¬X.IsInit w ∧ X.In w (none, l) ∧ X.ctaOf w = who ∧
      ∀ w', X.Writes w' → ¬X.IsInit w' → X.In w' (none, l) → w' = w

/-- This also covers partial executions. Object lifetime operations such as
freeing a fresh Tensor Memory cell do not consume its contents as data. -/
structure Accesses (count : Nat → Nat) : Prop where
  initialized : ∀ w l r, X.rf w l r → X.obj r = false → X.wv w ≠ .leftover
  confined : ∀ w l, X.Writes w → ¬X.IsInit w → X.In w l → X.space l = .global →
    ∃ x : Buffer, ∃ j < c.bytes x, AtByte k (c.base x + j) l ∧
      match x with
      | .counter => (X.ctaOf w).1 ≤ 1
      | .counts | .blocks => (X.ctaOf w).1 = 0
      | .part | .logs | .maps => (X.ctaOf w).1 = 1
      | .out | .lse => (X.ctaOf w).1 = 2
      | _ => False
  /-- A published count fixes the boundary even on an incomplete run. -/
  published : ∀ b < c.batch, ∀ d, Once k X (0,0) (c.base .counts + 4*b) 4 d → count b = d
  /-- No access at all to an unused slot, even if its previous tenant wrote it. -/
  unused : ∀ b < c.batch, ∀ i < c.nq b, ∀ h < 16, ∀ s < c.splits, count b ≤ s →
    ∀ z l, ¬X.IsInit z → X.In z l →
      (∀ j < 512, ¬AtByte k (c.base .part + 4 * c.vector (c.q b+i) h 0 s + j) l) ∧
      (∀ j < 4, ¬AtByte k (c.base .logs + 4 * c.logIndex (c.q b+i) h s + j) l)
  /-- Forward and combine get each count byte from the scheduler. -/
  counts : ∀ r l, X.Reads r → X.In r l → ∀ j < c.bytes .counts, AtByte k (c.base .counts+j) l →
    (X.ctaOf r).1 ∈ [1,2] ∧ ∃ w, X.rf w l r ∧ ¬X.IsInit w ∧ X.ctaOf w = (0,0)
  /-- Even an asynchronous fetch of a partial takes a forward write. -/
  handoff : ∀ r l, X.Reads r → X.In r l → ∀ x ∈ [Buffer.part, .logs],
    ∀ j < c.bytes x, AtByte k (c.base x+j) l →
      (X.ctaOf r).1 = 2 ∧ ∃ w, X.rf w l r ∧ ¬X.IsInit w ∧ (X.ctaOf w).1 = 1

/-- The actual counts partition each request. Every partial and final
component has a unique writer. The accuracy claim is for the whole context. -/
structure Output (count : Nat → Nat) : Prop where
  schedule : ∀ b < c.batch,
    Once k X (0,0) (c.base .counts + 4*b) 4 (count b) ∧ 1 ≤ count b ∧ count b ≤ c.splits
  partition : ∀ b < c.batch,
    (∀ s < count b, (c.piece b (count b) s).Nonempty) ∧
    ∀ j < c.nk b, ∃! s, s < count b ∧ j ∈ c.piece b (count b) s
  partials : ∀ b < c.batch, ∀ i < c.nq b, ∀ h < 16, ∀ s < count b, ∀ e < 128,
    let r := c.q b+i
    ∃ x o l, Once k X (1,x) (c.base .part + 4 * c.vector r h e s) 4 o ∧
      Once k X (1,x) (c.base .logs + 4 * c.logIndex r h s) 4 l
  attention : ∀ b < c.batch, ∀ i < c.nq b, ∀ h < 16, ∀ e < 128,
    let who := (2, 2*c.q b + (h * c.nq b + i) / 8)
    let r := c.q b+i
    ∃ o l, Once k X who (c.base .out + 2 * c.vector r h e 0) 2 o ∧
      Once k X who (c.base .lse + 4 * c.logIndex r h 0) 4 l ∧
      (Moderate c k b i h → Close c k b i h e (count b) o l)

end

def Results (texts : List String) : Prop :=
  ∀ ds, texts.mapM (decodeKernelText · (dependent := true)) = .ok ds →
    ∀ S : Launches, Contract S ds → S.Admits ds →
    ∀ runs, S.prog.Issued runs → ∀ (E : Type) (X : Exec _ E), S.prog.Executes runs X → X.Admitted →
    ∀ c p f a, S.launches = [p, f, a] → Host c p f a →
      ∃ count, Accesses c f.ℓ X count ∧ (S.prog.Complete runs → Output c f.ℓ X count)

end Lachesis.FA4SplitContext
