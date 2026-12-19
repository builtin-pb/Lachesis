import Proofs.FA4.Staging.Site
import Proofs.FA4.Matrix.Data

/-! # The accesses using the shared staging areas -/

namespace Lachesis.FA4.Staging

open Lachesis.Front
open Protocol (At)
open Lachesis.FA4.Matrix (Part mmaIssue product)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)} {f : Profile ℓ runs}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}

def InRange (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) (e : E) (c base size : Nat) : Prop :=
  ∀ l, G.In e l → ∃ n, base ≤ n ∧ n < base+size ∧ l = shared c n

/-- One use of a pair of load boxes. For Q the key index is always zero. -/
structure Batch (ℓ : KLaunch) where
  i : Nat
  z : Nat
  src : Source
  valid : src.valid (keys ℓ) z

namespace Batch

def base (b : Batch ℓ) := b.src.base (keys ℓ) b.i b.z
def full (b : Batch ℓ) := b.src.full (keys ℓ) b.i b.z
def empty (b : Batch ℓ) := b.src.empty (keys ℓ) b.i b.z
def phase (b : Batch ℓ) := b.src.phase (keys ℓ) b.i b.z
def load (b : Batch ℓ) (u : Nat) := (Op.load b.src u).point b.i b.z

def used (b : Batch ℓ) (a : Part) (z : Nat) : Prop :=
  (b.src = .q a.half ∧ a.isPV = false) ∨ (b.src = .kv a.isPV ∧ b.z = z)

end Batch

section Events

variable (d : KDecoded) (f : Profile ℓ runs) (G : Exec (ids (Thread ℓ) Nat Nat Loc) E)

structure Input (e : E) : Prop where
  ev : ∃ j src v, G.ev e = .unit j ⟨src,.read .weak (.feed .src) v⟩
  reach : ∀ l, G.In e l →
    ∃ idx ∈ [5,6,7], ∃ m ∈ mapAt ℓ d idx, ∃ n, Reaches m n ∧ ℓ.allocLoc 1 n = some l

structure Payload (t : Thread ℓ) (p : Point) (op : AsyncOp) (j e : E) : Prop where
  point : At f G t p 0 j
  issue : G.Issued e j op
  data : G.Data e

structure Fill (t : Thread ℓ) (b : Batch ℓ) (u : Nat) (j e : E) : Prop where
  tile : b.i < passes ℓ t.1
  loader : t.2.val/32 = 14
  winner : f.wins t
  box : u < 2
  payload : Payload f G t (b.load u) .bulkMb j e
  inside : InRange G e t.1 (b.base+16384*u) 16384
  writes : G.Writes e
  no_read : ¬G.Reads e
  value : (∃ n, G.wv e = .num n) ∨ ∃ r, Input d G r ∧ G.wv e = G.rv r

structure Consume (t : Thread ℓ) (b : Batch ℓ) (a : Part) (z : Nat) (j e : E) : Prop where
  tile : b.i < passes ℓ t.1
  engine : t.2.val/32 = 12
  winner : f.wins t
  key : z < keys ℓ
  half : a.half < 2
  part : a.j < 8
  used : b.used a z
  payload : Payload f G t (a.site (keys ℓ) b.i z) (mmaIssue (a.op (keys ℓ) b.i z)) j e
  inside : InRange G e t.1 b.base 32768
  ev : ∃ fp v, G.ev e = .unit j ⟨fp,.read .weak (.feed .src) v⟩

structure Write (t : Thread ℓ) (i g j k : Nat) (e : E) : Prop where
  tile : i < passes ℓ t.1
  lane : t.2.val/128 = 2
  half : g < 2
  vector : j < 16
  component : k < 4
  point : At f G t ((Op.vector g j).point i (keys ℓ)) 0 e
  ev : ∃ n v, G.ev e = .own t (t,n) 0 (.acc ⟨word t.1 (vectorBase t.2 g j) k,.write .weak v⟩)

structure Drain (t : Thread ℓ) (i g u : Nat) (j e : E) : Prop where
  tile : i < passes ℓ t.1
  warp : t.2.val/32 = 13
  winner : f.wins t
  half : g < 2
  box : u < 2
  payload : Payload f G t ((Op.store g u).point i 0) .bulkGroup j e
  inside : InRange G e t.1 (oBase g) 32768
  ev : ∃ fp v, G.ev e = .unit j ⟨fp,.read .weak (.feed .src) v⟩

def Shipped (e : E) : Prop :=
  ∃ t : Thread ℓ, ∃ i g u j rd dst,
    Drain f G t i g u j rd ∧ G.ev e = .unit j ⟨dst,.copy rd⟩ ∧
    ∀ l, G.In e l → ∃ n, Output.Writes ℓ d (.o (work ℓ t.1 i) g u) n ∧ ℓ.allocLoc 1 n = some l

inductive Touch (e : E) : Prop where
  | fill {t b u j} (h : Fill d f G t b u j e)
  | consume {t b a z j} (h : Consume f G t b a z j e)
  | write {t i g j k} (h : Write f G t i g j k e)
  | drain {t i g u j} (h : Drain f G t i g u j e)

end Events

end Lachesis.FA4.Staging
