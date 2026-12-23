import Proofs.Snapshot.Sampling.Trees.Reduce
import Mathlib.Data.Finset.Filter

/-!
# What the registers of a reduction stand for: sums, counts and last tokens

`Sums H A`: `H S v` says what `v` is of the tokens `S`, and `A` takes the values of two disjoint sets to their union's, where they lie in
different places (`Split`).
The kernel has three: the weight above a threshold (`weighs`), the number above it (`tallies`), and the last token above it
(`lasts`). Whatever tokens `D` a reduction is over, thread `t` reads those with `j / 4 % 1024 = t`, so each gives a tree
over the threads (`Sums.tree`), and the whole CTA's word is that of `D`.
-/

namespace Lachesis.Samp
open Targets.FiTopkToppSampling Lachesis.Float
export Targets.FiTopkToppSampling (Pos)

/-- `H S v`: `v` stands for the tokens `S`; `A v w z`: `z` is what the kernel makes of `v` and `w`. -/
structure Sums (H : Finset Nat → Nat → Prop) (A : Nat → Nat → Nat → Prop) : Prop where
  lt {S v} : H S v → v < 2 ^ 32
  comm {v w z} : A v w z → A w v z
  union {S T v w z} : Split S T → H S v → H T w → A v w z → H (S ∪ T) z

/-- The tokens of `D` that threads `a` up to `b` read. -/
def share (D : Finset Nat) (a b : Nat) : Finset Nat := D.filter fun j => a ≤ j / 4 % 1024 ∧ j / 4 % 1024 < b

/-- The tokens of the chunk `i`. -/
abbrev chunk (i : Nat) : Finset Nat := Finset.Ico (4096 * i) (4096 * (i + 1))

theorem share_all (D : Finset Nat) : share D 0 1024 = D :=
  Finset.filter_true_of_mem fun j _ => by omega

theorem share_chunk {i a b : Nat} (hb : b ≤ 1024) : share (chunk i) a b = Finset.Ico (4096 * i + 4 * a) (4096 * i + 4 * b) := by
  ext j; simp only [share, chunk, Finset.mem_filter, Finset.mem_Ico]; omega

theorem share_next {i t : Nat} (ht : t < 1024) : share (Finset.range (4096 * (i + 1))) t (t + 1) =
    share (Finset.range (4096 * i)) t (t + 1) ∪ {4096 * i + 4 * t} ∪ {4096 * i + 4 * t + 1} ∪ {4096 * i + 4 * t + 2} ∪
      {4096 * i + 4 * t + 3} := by
  ext j; simp only [share, Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_singleton]; omega

namespace Sums
variable {H : Finset Nat → Nat → Prop} {A : Nat → Nat → Nat → Prop} (F : Sums H A)
include F

/-- The threads' words over any tokens. -/
theorem tree (D : Finset Nat) : Tree (fun a b => H (share D a b)) A := by
  refine ⟨F.lt, F.comm, fun {a b c v w z} ab bc one h h' s => ?_⟩
  have := F.union ?_ h h' s
  · rwa [show share D a b ∪ share D b c = share D a c by
      ext j; simp only [share, Finset.mem_union, Finset.mem_filter, ← and_or_left]; exact and_congr_right fun _ => by omega] at this
  · rcases one with one | one
    · exact .inl (apart fun j hj j' hj' => by simp only [share, Finset.mem_filter] at hj hj'; unfold lane; omega)
    · exact .inr (.inl (apart fun j hj j' hj' => by simp only [share, Finset.mem_filter] at hj hj'; unfold warp; omega))

/-- **A thread's running value** takes in its four tokens of the next chunk. -/
theorem four {i t v₀ v₁ v₂ v₃ v₄ r₀ r₁ r₂ r₃ : Nat} (ht : t < 1024) (h : H (share (Finset.range (4096 * i)) t (t + 1)) v₀)
    (h₀ : H {4096 * i + 4 * t} r₀) (h₁ : H {4096 * i + 4 * t + 1} r₁) (h₂ : H {4096 * i + 4 * t + 2} r₂)
    (h₃ : H {4096 * i + 4 * t + 3} r₃) (s₀ : A v₀ r₀ v₁) (s₁ : A v₁ r₁ v₂) (s₂ : A v₂ r₂ v₃) (s₃ : A v₃ r₃ v₄) :
    H (share (Finset.range (4096 * (i + 1))) t (t + 1)) v₄ := by
  rw [share_next ht]
  refine F.union ?_ (F.union ?_ (F.union ?_ (F.union ?_ h h₀ s₀) h₁ s₁) h₂ s₂) h₃ s₃ <;> refine .inr (.inr (apart fun j hj j' hj' => ?_)) <;>
    simp only [share, Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton] at hj hj' <;> unfold slot <;> omega

end Sums

/-! ## The three -/

variable {P : Nat → Nat} {x : Nat}

/-- `z` is a sum of `v` and `w`, in either order, flushed or not. -/
def Plus (v w z : Nat) : Prop := ∃ ftz, (AluOp.flt .add f32 1 .rn ftz false).gives [v, w] z = true ∨
  (AluOp.flt .add f32 1 .rn ftz false).gives [w, v] z = true

theorem Plus.of {ftz : Bool} {v w z : Nat} (h : (AluOp.flt .add f32 1 .rn ftz false).gives [v, w] z = true) : Plus v w z :=
  ⟨ftz, .inl h⟩

theorem weighs {k : Nat} (few : k ≤ 2 := by decide) : Sums (WeighBy P x k) Plus := by
  refine ⟨fun h => h.2.1.lt, fun ⟨f, h⟩ => ⟨f, h.symm⟩, fun d h h' ⟨f, s⟩ => ?_⟩
  rcases s with s | s
  · exact h.add h' d s few
  · rw [Finset.union_comm]; exact h'.add h d.symm s few

theorem tallies : Sums (Tally P x) fun v w z => z = (v + w) % 2 ^ 32 :=
  ⟨fun h => by rw [h]; omega, fun h => by rw [h, Nat.add_comm], fun d h h' s => h.add h' d.disjoint (beq_iff_eq.mpr s)⟩

/-- `v` is a token of `S` more probable than `x`, or `2 ^ 32 - 1`; the last such one, and `2 ^ 32 - 1` only where there is
none, if all are below `2 ^ 31`, where the kernel's signed order is the tokens'. -/
def Last (P : Nat → Nat) (x : Nat) (S : Finset Nat) (v : Nat) : Prop := v < 2 ^ 32 ∧ (v = 2 ^ 32 - 1 ∨ v ∈ over P x S) ∧
  ((∀ j ∈ over P x S, j < 2 ^ 31) → ∀ j ∈ over P x S, v < 2 ^ 31 ∧ j ≤ v)

/-- `z` is the greater of `v` and `w` as signed numbers. -/
def Smax (v w z : Nat) : Prop := z = if toInt 32 v < toInt 32 w then w % 2 ^ 32 else v % 2 ^ 32

theorem Smax.comm {v w z : Nat} (h : Smax v w z) : Smax w v z := by
  unfold Smax toInt at *; rw [h]; split_ifs <;> omega

theorem lasts : Sums (Last P x) Smax := by
  refine ⟨And.left, Smax.comm, fun {S T v w z} _ h h' s => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  have le : z = v ∧ toInt 32 w ≤ toInt 32 v ∨ z = w ∧ toInt 32 v < toInt 32 w := by unfold Smax at s; split at s <;> omega
  rw [Last, show over P x (S ∪ T) = over P x S ∪ over P x T from Finset.filter_union ..]
  simp only [Finset.mem_union]
  refine ⟨by omega, ?_, fun small j hj => ?_⟩
  · rcases le with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact h2.imp_right .inl
    · exact h2'.imp_right .inr
  have a := h3 fun j hj => small j (.inl hj)
  have b := h3' fun j hj => small j (.inr hj)
  have nv : v = 2 ^ 32 - 1 ∨ v < 2 ^ 31 := h2.imp_right fun h => (a v h).1
  have nw : w = 2 ^ 32 - 1 ∨ w < 2 ^ 31 := h2'.imp_right fun h => (b w h).1
  have signed : ∀ y, (y = 2 ^ 32 - 1 → toInt 32 y = -1) ∧ (y < 2 ^ 31 → toInt 32 y = y) := fun y => by unfold toInt; omega
  have := signed v
  have := signed w
  rcases hj with hj | hj
  · have := a j hj; omega
  · have := b j hj; omega

/-! ## One token -/

/-- Whether a probability is above `x`, by `setp.leu`: 0 if so. -/
theorem leu_eq {q x p : Nat} (h : p = if (⟨true, true, false, true⟩ : Rel).holds ((f32.ex true q).cmp (f32.ex true x)) = true then 1 else 0) :
    p = if Less x q then 0 else 1 := setp_leu.mp (beq_iff_eq.mpr h)

theorem gt_eq {q x p : Nat} (h : p = if (⟨false, false, true, false⟩ : Rel).holds ((f32.ex true q).cmp (f32.ex true x)) = true then 1 else 0) :
    p = if Less x q then 1 else 0 := setp_gt.mp (beq_iff_eq.mpr h)

theorem over_one {j : Nat} : over P x {j} = if Less x (P j) then {j} else ∅ := Finset.filter_singleton ..

/-- No token, no last one. -/
theorem Last.empty : Last P x ∅ (2 ^ 32 - 1) := ⟨by omega, .inl rfl, fun _ j hj => by simp at hj⟩

/-- **A later token** is the last one if it is above `x`; else what was stays. -/
theorem Last.next {S : Finset Nat} {v j : Nat} (h : Last P x S v) (after : ∀ i ∈ S, i < j) (hj : j < 2 ^ 32) :
    Last P x (S ∪ {j}) (if Less x (P j) then j else v) := by
  rw [Last, show over P x (S ∪ {j}) = over P x S ∪ over P x {j} from Finset.filter_union .., over_one]
  split
  · refine ⟨hj, .inr (by simp), fun small i hi => ⟨small j (by simp), ?_⟩⟩
    rcases Finset.mem_union.mp hi with hi | hi
    · exact (after i (Finset.mem_filter.mp hi).1).le
    · exact (Finset.mem_singleton.mp hi).le
  · rwa [Finset.union_empty]

end Lachesis.Samp
