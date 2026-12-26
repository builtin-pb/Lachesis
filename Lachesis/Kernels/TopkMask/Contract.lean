import Front.Prog
import Proofs.Kit.Host

/-! # FlashInfer's radix mask on a B300

One stream, one cached buffer. Only the inputs and output of the current call
are live beside it. Their allocation numbers name distinct lifetimes, even
when the allocator reuses addresses. See host.md for each clause. -/

namespace Lachesis.TopkMask
open Front

def vocab (ℓ : KLaunch) : Nat := ℓ.arg 4

/-- One third of the vocabulary, rounded up to a vector of four. -/
def chunk (ℓ : KLaunch) : Nat := 4 * ((vocab ℓ + 11) / 12)

def rows (ℓ : KLaunch) : Nat := ℓ.arg 5

def k (ℓ : KLaunch) (r : Nat) : Nat := ℓ.word (ℓ.arg 2 + 4 * r)

/-- Allocation 0 is the stream's. In each call 1 is k, 2 the logits, 3 the result. -/
def memory (j i : Nat) : Nat := if i = 0 then 0 else 3 * j + i

/-- The j-th decode step. The three blocks of a group take another row
when the batch has more rows than there are groups. -/
structure Call (state j : Nat) (g : Launched) : Prop where
  stream : g.device = 0 ∧ g.inFlight = [] ∧ g.prereqs = (if j = 0 then [] else [j - 1])
  ordinary : g.multi = [] ∧ g.memory = memory j
  gpu : g.ℓ.arch = Env.b300
  batch : 1 ≤ rows g.ℓ ∧ rows g.ℓ ≤ 1024
  width : vocab g.ℓ % 4 = 0 ∧ 2 * 57588 < vocab g.ℓ ∧ vocab g.ℓ ≤ 3 * 57588
  grid : g.ℓ.grid = (3 * min (148 / 3) (rows g.ℓ), 1, 1)
  block : g.ℓ.block = (1024, 1, 1) ∧ g.ℓ.cluster = (1, 1, 1)
  shared : g.ℓ.dyn = 2080 + 4 * chunk g.ℓ
  params : g.ℓ.args = [g.ℓ.arg 0, g.ℓ.arg 1, g.ℓ.arg 2, 0, vocab g.ℓ, rows g.ℓ, state, chunk g.ℓ, 3]
  buffers : g.ℓ.allocs.map (fun a => (a.base, a.size)) =
    [(state, 2 ^ 20), (g.ℓ.arg 2, 4 * rows g.ℓ),
     (g.ℓ.arg 0, 4 * rows g.ℓ * vocab g.ℓ), (g.ℓ.arg 1, 4 * rows g.ℓ * vocab g.ℓ)]
  aligned : state % 8 = 0 ∧ g.ℓ.arg 2 ≠ 0 ∧ g.ℓ.arg 2 % 4 = 0 ∧
    g.ℓ.arg 0 % 16 = 0 ∧ g.ℓ.arg 1 % 16 = 0
  logits : g.ℓ.Written (g.ℓ.arg 0) (4 * rows g.ℓ * vocab g.ℓ)
  gathered : g.ℓ.Written (g.ℓ.arg 2) (4 * rows g.ℓ)
  limits : ∀ r < rows g.ℓ, 1 ≤ k g.ℓ r ∧ k g.ℓ r ≤ vocab g.ℓ

/-- Only the allocation starts zeroed. Launches.Admits supplies the nonempty
list, the one decoded kernel, the disjoint ranges and the mapping of initial
bytes. A later launch has no new initial state for memory 0. -/
def Contract (S : Launches) (_ : List KDecoded) : Prop :=
  (∀ b < 2 ^ 20, S.init 0 b = some 0) ∧
  ∃ state, ∀ j g, S.launches[j]? = some g → Call state j g

end Lachesis.TopkMask
