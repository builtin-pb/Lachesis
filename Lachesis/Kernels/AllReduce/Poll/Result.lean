import Kernels.AllReduce.Poll.Spin
import Kernels.AllReduce.Region

/-!
# What the vector tests report

Even with a bad address the whole segment emits only reads and failures.
With the expected addresses the records take two forms: vector loads
and scalar tests followed by their waits. For each vector register we
retain the supplying load. A completed check of a word also retains
either a full value or a scalar wait no later than this load.
-/

namespace Lachesis.AllReduce.Poll
open Front Flow

abbrev Log := List (Nat × Record)
abbrev Bytes := Nat → Nat → List Location
abbrev Values := Nat → Nat → Nat

def vec (mem : Bytes) (q : Nat) : List (List Location) := [mem q 0,mem q 1,mem q 2,mem q 3]

def vector (mem : Bytes) (q : Nat) (u : Told) : Record :=
  readVec (vec mem q) (.strong .relaxed .sys) u

/-- The mapping of the vector and each of its scalar components. -/
structure Located (e : Env Reg Location) (n : Nat) (v : Nat → Nat) (mem : Bytes) : Prop where
  vectors : ∀ q < n, e.elems (.sp .global) 4 4 (v q % 2^64) = some (vec mem q)
  scalars : ∀ q < n, ∀ w < 4, e.bytes (.sp .global) 4 4 ((v q + 4*w) % 2^64) = some (mem q w)

def Quiet (r : Record) : Prop :=
  r.unit = [] ∧ ∀ stage ∈ r.own, ∀ x ∈ stage, x = .fail ∨
    ∃ ls use v, x = .acc ⟨ls,.read (.strong .relaxed .sys) use v⟩

def Action (n : Nat) (mem : Bytes) (r : Record) : Prop :=
  (∃ q < n, ∃ u, r = vector mem q u) ∨ ∃ q < n, ∃ w < 4, ∃ u, r = spinRead (mem q w) u

def Tested (mem : Bytes) (rs : Log) (q w i : Nat) : Prop :=
  ∃ j ≤ i, (∃ u c, (j,vector mem q u) ∈ rs ∧ reply u c w % 2^32 ≠ 2^31) ∨
    ∃ u, (j,spinRead (mem q w) u) ∈ rs

/-- Slots below `loaded` are present. Words below `checked` have passed
a test. These counts are independent during the first load sequence. -/
structure Result (e : Env Reg Location) (n : Nat) (v : Nat → Nat)
    (rs : Log) (V : Values) (loaded checked : Nat) : Prop where
  quiet : ∀ i r, (i,r) ∈ rs → Quiet r
  actions : ∀ {mem}, Located e n v mem → ∀ i r, (i,r) ∈ rs → Action n mem r
  words : ∀ {mem}, Located e n v mem → ∀ q < loaded,
    ∃ i u c, (i,vector mem q u) ∈ rs ∧ (∀ w < 4, V q w = reply u c w) ∧
      ∀ w < 4, 4*q+w < checked → Tested mem rs q w i

theorem Quiet.fail : Quiet (.fail ⟨[],[]⟩) := by simp [Quiet,StepOut.fail]

theorem Quiet.read (ls : List (List Location)) (u : Told) :
    Quiet (readVec ls (.strong .relaxed .sys) u) := by
  refine ⟨rfl,?_⟩
  intro stage hs x hx
  obtain rfl := List.mem_singleton.mp hs
  obtain ⟨⟨l,i⟩,_,rfl⟩ := List.mem_map.mp hx
  exact .inr ⟨l,.ret,_,rfl⟩

theorem Quiet.spin (ls : List Location) (u : Told) : Quiet (spinRead ls u) := by
  refine ⟨rfl,?_⟩
  intro stage hs x hx
  rcases List.mem_cons.mp hs with rfl|hs
  · obtain rfl := List.mem_singleton.mp hx
    exact .inr ⟨_,_,_,rfl⟩
  · obtain rfl := List.mem_singleton.mp hs
    obtain rfl := List.mem_singleton.mp hx
    exact .inr ⟨_,_,_,rfl⟩

theorem Tested.extend {mem : Bytes} {rs : Log} {q w i j : Nat}
    (h : Tested mem rs q w i) (us : Log) (le : i ≤ j) : Tested mem (rs++us) q w j := by
  obtain ⟨k,ki,t⟩ := h
  refine ⟨k,ki.trans le,?_⟩
  rcases t with ⟨u,c,hu,yes⟩ | ⟨u,hu⟩
  · exact .inl ⟨u,c,List.mem_append_left _ hu,yes⟩
  · exact .inr ⟨u,List.mem_append_left _ hu⟩

end Lachesis.AllReduce.Poll
