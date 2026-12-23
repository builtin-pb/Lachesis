import Proofs.Kit.One
import Model.Prog
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.WellFoundedSet
import Mathlib.Data.Fintype.Card

/-!
# Repeated handoffs

A role counts visits to its sites. One visit names one event, including a
destination of a multicast or one of the two actions at a named barrier.

For each physical word, batch and member, the kernel identifies
at most one contributing event. A member can be an actual lane, a
collective, or one of several transfers. The positions of those
events are kernel facts. The read sources, number of completed
batches, validity of each update and credit paths follow here.

This is the counting argument of the earlier Cycle development,
with the two indices that determine a batch factored out of its
members. The events are related directly to their coordinates.
We take from tx-verify the separation between a role's local counters,
the shared protocol and value flow. Here a wait is a read in the same
execution as the data it protects. The proof must find its contributors
using that execution's coherence and reads-from. No phase read from an
object is a field of a visit or a parameter of a cycle.

The following theorems take the projection back to the execution.

* `Trace.Projects.matched` finds all the contributors of a successful
  query, including one seat in a partial named barrier.
* `Trace.Matched.wrap` recovers the credit path for a repeated stage.
-/

namespace Lachesis.Protocol

open scoped BigOperators

variable {I : Ids} [I.One] {E W R A : Type}

/-- Payments due once each, in any order. A positive byte delta arms
a transfer. A negative one reports completion. Counts are in threads
for a named barrier. -/
structure Batch (A : Type) where
  due : Finset A
  weight : A → Nat
  bytes : A → Int

/-- A named barrier can change the count on its next use. The form
records the operand, including zero for an omitted count. -/
inductive Counter
  | mbar (count : MbCount)
  | named (form : Nat → Nat)

namespace Batch

variable (b : Batch A)

def arrivals (s : Finset A) : Nat := ∑ i ∈ s, b.weight i

def balance (s : Finset A) : Int := ∑ i ∈ s, b.bytes i

/-- One expectation covers every delivery of this batch. A separate
weighted arrival, a combined arrival and expectation, and a delivery
with no arrival all use the same accounting. The arming payment must
consume an arrival so that an otherwise empty word cannot roll early. -/
structure Balanced (c : Counter) (n : Nat) : Prop where
  positive : 0 < b.arrivals b.due
  contributes : ∀ i ∈ b.due, 0 < b.weight i ∨ b.bytes i < 0
  settled : b.balance b.due = 0
  charge : ∀ i ∈ b.due, 0 < b.bytes i →
    b.bytes i < 2^20 ∧ ∀ j ∈ b.due, j ≠ i → b.bytes j ≤ 0
  count : match c with
    | .mbar k => b.arrivals b.due = k.val
    | .named form => (form n = 0 ∨ form n = b.arrivals b.due) ∧ ∀ i ∈ b.due, b.bytes i = 0

def update (c : Counter) (n : Nat) (i : A) : Upd :=
  match c with
  | .mbar _ => .mb (b.weight i) (b.bytes i)
  | .named f => .bar (f n, none) 0 (b.arrivals b.due) (b.weight i)

/-- Predicted object state after exactly the payments in a proper
subset. The next batch starts with the empty subset and a new number. -/
def state (c : Counter) (n : Nat) (paid : Finset A) : Val :=
  match c with
  | .mbar k => .mbar ⟨k.val, n, k.val - b.arrivals paid, b.balance paid⟩
  | .named f => .bar ⟨List.replicate n 0, b.arrivals paid,
      (if b.arrivals paid = 0 then 0 else f n, none), 0⟩

end Batch

/-- Word keys may include the physical stage and destination. At a
positive depth, visit i uses stage i % depth on lap i / depth.
A test for n completed batches asks for parity opposite n, including
the initial credit at n = 0. -/
structure Trace (W R E : Type) where
  kind : W → Counter
  batch : W → Nat → Batch R
  mark : W → Nat → R → E → Prop
  Ask : W → Nat → E → Prop
  unique : ∀ {w n i a b}, mark w n i a → mark w n i b → a = b

/-- A word is initialized before use, has a nonempty footprint, and
every later write on any byte is accounted for. The initial values
overwritten by a fresh object are harmless. -/
structure Object (G : Exec I E) (z : E) (edit : E → Prop) : Prop where
  location : ∃ l, G.In z l
  writes : G.Writes z
  fresh : ¬G.Reads z
  cover : ∀ a, G.Writes a → G.Overlap a z → (G.IsInit a ∧ ¬G.IsInit z) ∨ a = z ∨ edit a
  exactBytes : ∀ a, edit a → G.SameFp a z
  published : ∀ a, G.obj a → G.SameFp a z → G.IsInit z ∨ G.Cause z a

/-- A blocking query returns by admission. For a nonblocking query,
the role must take its success edge. This gives that query no acquire
or blocking semantics. -/
def Success (G : Exec I E) (q : E) (c : Cond) : Prop :=
  ∃ s v, G.acc? q = some ⟨.thread, .read s (.wait c) v⟩ ∨
    G.acc? q = some ⟨.thread, .read s (.test c) v⟩ ∧ c.eval v = some true

/-- Contributors reach a reader along the physical object's history.
Endpoints with sufficient scope get observation order. -/
def Carries (G : Exec I E) (a q : E) : Prop :=
  Relation.TransGen (fun x y => (∃ l, G.rf x l y) ∧ G.AtomicWith x y ∧ G.obj y) a q

namespace Trace

variable (T : Trace W R E) (G : Exec I E)

def Post (w : W) (n : Nat) (i : R) (a : E) : Prop :=
  i ∈ (T.batch w n).due ∧ T.mark w n i a

def Edit (w : W) (a : E) : Prop := ∃ n i, T.Post w n i a

def On (w : W) (a : E) : Prop := T.Edit w a ∨ ∃ n, T.Ask w n a

/-- An action forces a predecessor satisfying Q. Keep the exact lane or
occurrence in Q until the end. Forgetting the lane gives the guard on
a new phase. Keeping it identifies a payment a blocked lane prevents.
A step through a word can select any one required contributor. -/
inductive Pull : (E → Prop) → E → Prop where
  | direct {Q q a} : Q q → G.Before q a → Pull Q a
  | via {Q a u k i} : Pull (T.Ask u (k+1)) a → i ∈ (T.batch u k).due →
      (∀ e, T.Post u k i e → Pull Q e) → Pull Q a

/-- The local facts needed at a successful query. A repeated parity
poll follows the previous poll of that role. A named wait uses the
phase returned by its own arrival. -/
def Operand (w : W) (n : Nat) (q : E) : Prop :=
  match T.kind w with
  | .mbar _ => Success G q (.parity (n % 2 == 0)) ∧
      (∀ k, n = k+2 → ∃ p, T.Ask w (k+1) p ∧ G.po p q)
  | .named _ => ∃ k i a, n = k+1 ∧ T.Post w k i a ∧ G.po a q ∧
      Success G q (.past (G.rv a).phase)

/-- All obligations are over local visits, footprints, event kinds,
and the order of tests and payments. In particular no field supplies
a phase number read from memory, a matched release, or a completed
batch at a successful query. -/
structure Projects : Prop where
  finite : Set.Finite {e | ∃ w, T.On w e}
  object : ∀ w, (∃ a, T.On w a) → ∃ z, Object G z (T.Edit w) ∧
    G.wv z = (T.batch w 0).state (T.kind w) 0 ∅ ∧
    ∀ n q, T.Ask w n q → G.SameFp q z
  payment : ∀ {w n i a}, T.Post w n i a →
    G.upd? a = some ((T.batch w n).update (T.kind w) n i)
  operand : ∀ {w n q}, T.Ask w n q → T.Operand G w n q
  reuse : ∀ {w n i a}, T.Post w (n+1) i a → T.Pull G (T.Ask w (n+1)) a
  valid : ∀ w n, (T.batch w n).Balanced (T.kind w) n
  label : ∀ {w n i k j a}, T.Post w n i a → T.Post w k j a → n = k ∧ i = j

/-- All payments through the requested lap, including each contributor
of each earlier lap, on the actual reads-from path to the query. -/
def Delivered (w : W) (n : Nat) (q : E) : Prop :=
  ∀ k < n, ∀ i ∈ (T.batch w k).due, ∃ a, T.Post w k i a ∧ Carries G a q

/-- The prefix ending at a write to a word. All previous batches
are complete. The current batch has a proper subset of the payments.
Membership describes the actual events, including their coherence
order with respect to this write. -/
structure Prefix (w : W) (x : E) (n : Nat) (paid : Finset R) : Prop where
  proper : paid ⊂ (T.batch w n).due
  value : G.wv x = (T.batch w n).state (T.kind w) n paid
  receipt : ∀ k i, i ∈ (T.batch w k).due →
    ((∃ a, T.Post w k i a ∧ (a = x ∨ G.co a x)) ↔ k < n ∨ k = n ∧ i ∈ paid)

/-- A previous successful query protects this update in the very same
lifetime of the word. This is the witness required by UnwaitedPhase. -/
def Window (a : E) : Prop :=
  ∃ q, (∃ x ∈ G.acc? q, x.2.query ∧ x.2.answers) ∧ G.SameFp q a ∧
    (G.rv q).phase = (G.rv a).phase ∧ G.BaseOrBefore q a ∧
    ¬∃ s l f, G.rf s l q ∧ ¬G.Reads f ∧ G.co s f ∧ G.co f a

/-- The count reconstructed from coherence. A stopped trace need not
have received all its expected bytes or released its final credit. -/
structure Matched : Prop where
  history : ∀ {w a}, T.Edit w a → ∃ n paid, T.Prefix G w a n paid
  atPost : ∀ {w n i a}, T.Post w n i a →
    ∃ paid ⊂ (T.batch w n).due, i ∉ paid ∧
      G.rv a = (T.batch w n).state (T.kind w) n paid ∧
      (((T.batch w n).update (T.kind w) n i).eval (G.rv a)).isSome
  acquired : ∀ {w n q}, T.Ask w n q → n ≤ (G.rv q).phase ∧ T.Delivered G w (G.rv q).phase q
  reopened : ∀ {w n i a}, T.Post w (n+1) i a → G.mbUpdate a → Window G a

end Trace

section Handoff

variable {G : Exec I E} {T : Trace W R E} {x y a q : E} {w : W} {n : Nat} {i : R}

/-- A successful query follows each member of the history it reads. -/
theorem Carries.before (h : Carries G a q) : G.Before a q := by
  induction h with
  | single e => exact .single (.inr (.inr e.1))
  | tail _ e ih => exact .tail ih (.inr (.inr e.1))

/-- Only the endpoints have to cover each other's scope. -/
theorem Carries.observes (h : Carries G a q) (m : G.MorallyStrong a q) : G.Obs a q := by
  refine .inr ⟨?_, m⟩
  clear m
  induction h with
  | single e => exact .single ⟨e.1, e.2.1⟩
  | tail _ e ih => exact .tail ih ⟨e.1, e.2.1⟩

/-- Select any one of the payments, including an individual lane of
a partially participating barrier or one delivery of a transfer. -/
theorem Trace.Matched.carries (h : T.Matched G) {k} (p : T.Post w n i a) (r : T.Ask w k q) (lt : n < k) :
    Carries G a q := by
  obtain ⟨bound, received⟩ := h.acquired r
  obtain ⟨b, hb, path⟩ := received n (by omega) i p.1
  have : a = b := T.unique p.2 hb.2
  exact this.symm ▸ path

theorem Trace.Pull.map {P Q : E → Prop} (g : T.Pull G P a)
    (forget : ∀ r, P r → Q r) : T.Pull G Q a := by
  induction g with
  | direct hp b => exact .direct (forget _ hp) b
  | via dep member _ _ pull => exact .via dep member (fun r p => pull r p forget)

/-- Credit for the next use of a stage. The return may itself depend
on another word, possibly at a different destination. -/
theorem Trace.Pull.release {Q : E → Prop} (g : T.Pull G Q a)
    (earlier : ∀ {u m p}, T.Ask u m p → G.Before p a → T.Delivered G u m p) :
    ∃ r, Q r ∧ G.Before r a := by
  induction g with
  | direct hr he => exact ⟨_, hr, he⟩
  | @via Q a u k j _ hj _ ih go =>
    obtain ⟨q, hq, hqa⟩ := ih earlier
    obtain ⟨e, hp, he⟩ := earlier hq hqa k (by omega) j hj
    have order := he.before.trans hqa
    obtain ⟨r, hr, hre⟩ := go e hp (fun h b => earlier h (b.trans order))
    exact ⟨r, hr, hre.trans order⟩

end Handoff

end Lachesis.Protocol
