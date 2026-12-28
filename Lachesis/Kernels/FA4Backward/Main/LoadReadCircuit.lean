import Kernels.FA4Backward.Main.LoadReadBook

/-! # Linking the two words of each transfer

Use a single tile number on the sending and receiving side. The
loader tests free(i) before issuing full(i); the consumer tests
full(i+1) before issuing free(i). There is one last test of free
after all the fills, and Kᵗ has no return word. -/

namespace Lachesis.Backward.Main.Load
open Front Setup Exec

set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

inductive Feed | q | g | log | dot | qt | kt
  deriving DecidableEq

namespace Feed

variable {S : Launches} {D : Setup S} {t : S.Thread} {i j : Nat} {z : Feed} {b : Bool}

/-- Byte offset of the full word. -/
def ready : Feed → Nat
  | .q => 0
  | .g => 16
  | .log => 32
  | .dot => 48
  | .qt => 304
  | .kt => 320

def localWord : Feed → Bool
  | .log | .dot => true
  | _ => false

def scope (z : Feed) := if z.localWord then Scope.cta else .cluster

/-- In rank one, warp 12 acquires a full tensor from its own loader. -/
def testScope (z : Feed) (b : Bool) (t : S.Thread) :=
  if b then z.scope else if z.localWord then .cta else if block t%2 = 0 then .cluster else .cta

def offset (z : Feed) (b : Bool) := if b then z.ready else z.ready+8

def mode (z : Feed) (b : Bool) (c i : Nat) :=
  if b then fullMode c z.ready i else emptyMode (z.ready+8)

def roleOf (z : Feed) (b : Bool) (t : S.Thread) : Prop :=
  if b then warp t = 13 else
  if z.localWord then 4 ≤ warp t ∧ warp t < 12 else warp t = 12

def book (z : Feed) (b : Bool) (D : Setup S) (t : S.Thread) : Book :=
  if b then loadBook D t else
  if z.localWord then statBook D t else if block t%2 = 0 then mmaBook D t else oddBook D t

def sectionNo (z : Feed) (n i : Nat) := if z = .qt then min (i+1) n else i

def Valid (z : Feed) (b : Bool) (n i : Nat) : Prop :=
  (if b then i ≤ n else i < n) ∧ (z = .kt → b = false ∧ i = 0)

def phase (b : Bool) (i : Nat) := if b then i else i+1

theorem book_exact (D : Setup S) (h : z.roleOf b t) :
    (z.book b D t).Exact (Main.actions D t) := by
  cases b
  · simp only [roleOf,book,Bool.false_eq_true,↓reduceIte] at h ⊢
    by_cases e : z.localWord = true
    · rw [if_pos e] at h ⊢
      exact stat_exact D h
    rw [if_neg e] at h ⊢
    split
    · exact mma_exact D h (by assumption)
    exact odd_exact D h (by assumption)
  exact load_exact D h

theorem Valid.bound (h : z.Valid b (work D t) i) :
    z.sectionNo (work D t) i < (z.book b D t).count := by
  have le := h.1
  cases b <;> cases z <;> by_cases rank : block t%2 = 0 <;>
    simp only [sectionNo,book,rank,loadBook,oddBook,statBook,mmaBook,localWord,reduceCtorEq,
      Bool.false_eq_true,↓reduceIte] at le ⊢ <;> omega

theorem index_eq {y : Feed} {c : Bool} (e : z.offset b = y.offset c) :
    z = y ∧ b = c := by
  revert e
  cases z <;> cases y <;> cases b <;> cases c <;> decide

theorem full_or_empty (z : Feed) (b : Bool) (ok : z = .kt → b = true) :
    z.offset b ∈ [0,8,16,24,32,40,48,56,304,312,320] := by
  revert ok
  cases z <;> cases b <;> decide

theorem phase_before {n : Nat} (h : z.Valid b n i) (lt : j < i) : z.Valid b n j := by
  refine ⟨?_,fun hz => absurd (h.2 hz).2 (by omega)⟩
  have hi := h.1
  cases b <;> simp only [Bool.false_eq_true,↓reduceIte] at hi ⊢ <;> omega

theorem advancing {n : Nat} (z : Feed) (lt : i < j) (next : j < n) :
    z.sectionNo n i < z.sectionNo n j := by
  unfold sectionNo
  split <;> omega

end Feed
end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.Feed.book_exact
