import Proofs.Snapshot.Sampling.Reals
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# What the kernel's reduction trees add up

A register of a reduction holds the weight, or the number, of the tokens of some set that are more probable than a
threshold. `Weigh` and `Tally` say so; each combines over disjoint sets by the kernel's additions, in whatever tree, and
over a whole row is `Weight` and count.
-/

namespace Targets.FiTopkToppSampling
open Lachesis Lachesis.Float

/-- A sum does not depend on the order in which its numbers are listed. -/
theorem FloatSum.perm {xs ys : List Nat} {v : Nat} (h : FloatSum xs v) (hp : ys.Perm xs) : FloatSum ys v := by
  cases h with
  | none => rw [hp.eq_nil]; exact .none
  | one => rw [List.perm_singleton.mp hp]; exact .one _
  | add h1 h2 h3 h4 => exact .add h1 h2 h3 (hp.trans h4)

section
variable (P : Nat → Nat) (x : Nat)

/-- The tokens of `S` more probable than `x`. -/
abbrev over (S : Finset Nat) : Finset Nat := S.filter fun j => Less x (P j) = true

/-- Where token `j` is read: its lane, its warp, and which of the thread's tokens it is, four a chunk. -/
def lane (j : Nat) : Nat := j / 4 % 32
def warp (j : Nat) : Nat := j / 4 % 1024 / 32
def slot (j : Nat) : Nat := 4 * (j / 4096) + j % 4

/-- How many additions a number of `S` goes through at most, where sums are over lanes, over warps and over a thread's
tokens. -/
def depth (S : Finset Nat) : Nat := (S.image lane).card + (S.image warp).card + (S.image slot).card - 3

/-- `S` and `T` lie in different lanes, in different warps, or in different places of their threads. -/
def Split (S T : Finset Nat) : Prop := Disjoint (S.image lane) (T.image lane) ∨ Disjoint (S.image warp) (T.image warp) ∨
  Disjoint (S.image slot) (T.image slot)

/-- The exact weight of the tokens of `S` above `x`. -/
noncomputable def mass (S : Finset Nat) : ℝ := ∑ j ∈ over P x S, real (P j)

/-- The probabilities of `S` are in `[0, 1]`, and its tokens' ids have 32 bits. -/
abbrev Units (S : Finset Nat) : Prop := ∀ j ∈ S, j < 2 ^ 32 ∧ P j ≤ 0x3F800000

/-- **`v` is near the exact weight**, after `depth S` roundings and `k` more, where the row's numbers are in `[0, 1]`. -/
def Near (k : Nat) (S : Finset Nat) (v : Nat) : Prop := Units P S → v < 0x7F800000 ∧ Off (depth S + k) (real v) (mass P x S)

/-- `v`, a positive float, is a floating-point sum of the probabilities above `x` among the tokens `S`, near the exact one. -/
def WeighBy (k : Nat) (S : Finset Nat) (v : Nat) : Prop := FloatSum ((over P x S).toList.map P) v ∧ Pos v ∧ Near P x k S v

abbrev Weigh := WeighBy P x 0

/-- `c` is the number of tokens of `S` more probable than `x`, in 32 bits. -/
def Tally (S : Finset Nat) (c : Nat) : Prop := c = (over P x S).card % 2 ^ 32

variable {P x} {S T : Finset Nat} {a b c j k n v p q : Nat} {ftz : Bool}

/-! ## One token -/

theorem Weigh.empty : Weigh P x ∅ 0 := ⟨by simpa using FloatSum.none, .zero, fun _ => ⟨by omega, by simp [Off, mass, real_zero]⟩⟩

theorem Weigh.one (hx : Pos x) (hj : P j < 2 ^ 32) : Weigh P x {j} (if Less x (P j) then P j else 0) := by
  unfold Weigh WeighBy over
  rw [Finset.filter_singleton]
  split
  · next h =>
    refine ⟨by simpa using FloatSum.one (P j), (less_pos hx hj h).1, fun all => ?_⟩
    have := all j (by simp)
    simp [Off, depth, mass, over, Finset.filter_singleton, h]; omega
  · next h => exact ⟨by simpa using FloatSum.none, .zero, fun _ => ⟨by omega, by simp [Off, mass, over, Finset.filter_singleton, h, real_zero]⟩⟩

theorem Tally.empty : Tally P x ∅ 0 := rfl

theorem Tally.one : Tally P x {j} (if Less x (P j) then 1 else 0) := by
  unfold Tally over
  rw [Finset.filter_singleton]
  split <;> rfl

/-! ## Disjoint sets -/

theorem Split.symm (h : Split S T) : Split T S := h.imp (fun h => h.symm) (Or.imp (fun h => h.symm) fun h => h.symm)

theorem Split.disjoint (h : Split S T) : Disjoint S T := by
  rcases h with h | h | h <;> exact h.of_image_finset

/-- Two sets that `f` keeps apart. -/
theorem apart {f : Nat → Nat} (h : ∀ j ∈ S, ∀ j' ∈ T, f j ≠ f j') : Disjoint (S.image f) (T.image f) := by
  simpa only [Finset.disjoint_iff_ne, Finset.forall_mem_image] using h

private theorem image_card (f : Nat → Nat) (h : S ⊆ T) : (S.image f).card ≤ (T.image f).card :=
  Finset.card_le_card (Finset.image_subset_image h)

theorem depth_mono (h : S ⊆ T) : depth S ≤ depth T := by
  have := image_card lane h; have := image_card warp h; have := image_card slot h
  unfold depth; omega

/-- Joining two such sets makes room for one addition. -/
theorem Split.depth (h : Split S T) (s : S.Nonempty) (t : T.Nonempty) : max (depth S) (depth T) + 1 ≤ Targets.FiTopkToppSampling.depth (S ∪ T) := by
  have pos : ∀ (f : Nat → Nat) {A : Finset Nat}, A.Nonempty → 0 < (A.image f).card := fun f A h => Finset.card_pos.mpr (h.image f)
  have sum : ∀ f : Nat → Nat, Disjoint (S.image f) (T.image f) → ((S ∪ T).image f).card = (S.image f).card + (T.image f).card := fun f d => by
    rw [Finset.image_union, Finset.card_union_of_disjoint d]
  have l := fun f => image_card f (Finset.subset_union_left (s₁ := S) (s₂ := T))
  have r := fun f => image_card f (Finset.subset_union_right (s₁ := S) (s₂ := T))
  have := pos lane s; have := pos warp s; have := pos slot s
  have := pos lane t; have := pos warp t; have := pos slot t
  have := l lane; have := l warp; have := l slot
  have := r lane; have := r warp; have := r slot
  unfold Targets.FiTopkToppSampling.depth
  rcases h with h | h | h <;> have := sum _ h <;> omega

/-- The first `m` chunks have 32 lanes, 32 warps and `4 m` tokens of a thread. -/
theorem depth_le {m : Nat} (h : ∀ j ∈ S, j < 4096 * m) : depth S ≤ 4 * m + 61 := by
  have few : ∀ (f : Nat → Nat) (b : Nat), (∀ j < 4096 * m, f j < b) → (S.image f).card ≤ b := fun f b lt =>
    (Finset.card_le_card (Finset.image_subset_iff.mpr fun j hj => Finset.mem_range.mpr (lt j (h j hj)))).trans_eq (Finset.card_range b)
  have := few lane 32 fun j _ => by unfold lane; omega
  have := few warp 32 fun j _ => by unfold warp; omega
  have := few slot (4 * m) fun j _ => by unfold slot; omega
  unfold depth; omega

/-- The exact weights of disjoint sets add. -/
theorem mass_union (d : Disjoint S T) : mass P x (S ∪ T) = mass P x S + mass P x T := by
  unfold mass over
  rw [Finset.filter_union, Finset.sum_union (Finset.disjoint_filter_filter d)]

theorem mass_nonneg (h : Units P S) : 0 ≤ mass P x S :=
  Finset.sum_nonneg fun j hj => (unit_real (h j (Finset.mem_filter.mp hj).1).2).1

/-- They are at most one a token. -/
theorem mass_le (h : Units P S) : mass P x S ≤ 2 ^ 32 := by
  refine (Finset.sum_le_card_nsmul _ _ 1 fun j hj => (unit_real (h j (Finset.mem_filter.mp hj).1).2).2).trans ?_
  have := Finset.card_le_card (show over P x S ⊆ Finset.range (2 ^ 32) from fun j hj => Finset.mem_range.mpr (h j (Finset.mem_filter.mp hj).1).1)
  rw [Finset.card_range] at this
  rw [nsmul_eq_mul, mul_one]; exact_mod_cast this

theorem FloatSum.nothing {xs : List Nat} {v : Nat} (h : FloatSum xs v) (e : xs = []) : v = 0 := by
  induction h with
  | none => rfl
  | one => cases e
  | add _ _ r hp ih ih' =>
    subst e
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hp.nil_eq.symm
    obtain ⟨f, r⟩ := r
    rw [ih rfl, ih' rfl] at r
    exact add_zero' .zero r

theorem WeighBy.more {l : Nat} (h : WeighBy P x k S v) (kl : k ≤ l) : WeighBy P x l S v :=
  ⟨h.1, h.2.1, fun all => (h.2.2 all).imp_right fun off => off.more (real_nonneg (h.2.2 all).1) (mass_nonneg all) (by omega)⟩

/-- Such a weight is far from overflowing. -/
theorem WeighBy.small (h : WeighBy P x k S v) (all : Units P S) (few : k ≤ 2) : real v ≤ 2 ^ 33 := by
  have d := depth_le (S := S) (m := 2 ^ 20) fun j hj => (all j hj).1
  have few : base ^ (depth S + k) ≤ 2 := (base_pow (by omega)).trans (by
    have : ((depth S + k : Nat) : ℝ) ≤ 2 ^ 23 := by exact_mod_cast (by omega : depth S + k ≤ 2 ^ 23)
    linarith)
  exact (h.2.2 all).2.1.trans ((mul_le_mul few (mass_le all) (mass_nonneg all) zero_le_two).trans (by norm_num))

/-- **Adding the weights of disjoint sets**, flushed or not, weighs their union, where the depth `D` has room for one addition
more. -/
private theorem WeighBy.sum {D : Nat} (h : WeighBy P x k S a) (h' : WeighBy P x k T b) (hd : Disjoint S T)
    (room : S.Nonempty → T.Nonempty → max (depth S) (depth T) + k + 1 ≤ depth (S ∪ T) + D) (kD : k ≤ D) (few : k ≤ 2)
    (hv : (AluOp.flt .add f32 1 .rn ftz false).gives [a, b] v = true) : WeighBy P x D (S ∪ T) v := by
  refine ⟨.add h.1 h'.1 ⟨ftz, hv⟩ ?_, (fadd_iff h.2.1 h'.2.1 ftz).mp hv ▸ fadd_pos .., fun all => ?_⟩
  · rw [← List.map_append]
    refine List.Perm.map P (Multiset.coe_eq_coe.mp ?_)
    rw [← Multiset.coe_add, Finset.coe_toList, Finset.coe_toList, Finset.coe_toList, over, Finset.filter_union,
      ← Finset.disjUnion_eq_union _ _ (Finset.disjoint_filter_filter hd), Finset.disjUnion_val]
  -- the error
  rcases S.eq_empty_or_nonempty with rfl | s
  · obtain rfl := h.1.nothing (by simp)
    rw [zero_add' h'.2.1 hv]
    rw [Finset.empty_union] at all ⊢
    exact (h'.more kD).2.2 all
  rcases T.eq_empty_or_nonempty with rfl | t
  · obtain rfl := h'.1.nothing (by simp)
    rw [add_zero' h.2.1 hv]
    rw [Finset.union_empty] at all ⊢
    exact (h.more kD).2.2 all
  have allS : Units P S := fun j m => all j (Finset.mem_union_left _ m)
  have allT : Units P T := fun j m => all j (Finset.mem_union_right _ m)
  obtain ⟨fa, oa⟩ := h.2.2 allS
  obtain ⟨fb, ob⟩ := h'.2.2 allT
  have := room s t
  have ra := real_nonneg fa
  have rb := real_nonneg fb
  have ma := mass_nonneg (x := x) allS
  have mb := mass_nonneg (x := x) allT
  obtain ⟨fin, off⟩ := fadd_off h.2.1 h'.2.1 fa fb (by have := h.small allS few; have := h'.small allT few; norm_num at *; linarith)
  rw [(fadd_iff h.2.1 h'.2.1 ftz).mp hv, mass_union hd]
  exact ⟨fin, (off.trans ((oa.more (M := max (depth S) (depth T) + k) ra ma (by omega)).add (ob.more rb mb (by omega)))).more (real_nonneg fin)
    (add_nonneg ma mb) (by omega)⟩

/-- Adding the weights of sets in different places. -/
theorem WeighBy.add (h : WeighBy P x k S a) (h' : WeighBy P x k T b) (hs : Split S T)
    (hv : (AluOp.flt .add f32 1 .rn ftz false).gives [a, b] v = true) (few : k ≤ 2 := by decide) : WeighBy P x k (S ∪ T) v :=
  h.sum h' hs.disjoint (fun s t => by have := hs.depth s t; omega) le_rfl few hv

/-- Of any disjoint sets, at the cost of one more. -/
theorem WeighBy.add_any (h : WeighBy P x k S a) (h' : WeighBy P x k T b) (hd : Disjoint S T)
    (hv : (AluOp.flt .add f32 1 .rn ftz false).gives [a, b] v = true) (few : k ≤ 2 := by decide) : WeighBy P x (k + 1) (S ∪ T) v :=
  h.sum h' hd (fun _ _ => by have := depth_mono (Finset.subset_union_left (s₁ := S) (s₂ := T)); have := depth_mono (Finset.subset_union_right (s₁ := S) (s₂ := T)); omega)
    (by omega) few hv

theorem Tally.add (h : Tally P x S a) (h' : Tally P x T b) (hd : Disjoint S T)
    (hc : (AluOp.add 32).gives [a, b] c = true) : Tally P x (S ∪ T) c := by
  have hc : c = (a + b) % 2 ^ 32 := beq_iff_eq.mp hc
  unfold Tally over at *
  rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd), hc, h, h', ← Nat.add_mod]

/-! ## A row -/

private theorem above_perm (e : Nat) : (above P x e).Perm (over P x (Finset.range e)).toList :=
  (List.perm_ext_iff_of_nodup (List.nodup_range.filter _) (Finset.nodup_toList _)).mpr fun j => by simp

/-- Over the first `e` tokens the weight is the statement's (`Scanned`; with `e = n`, `Weight`). -/
theorem WeighBy.above (h : WeighBy P x k (Finset.range n) v) : FloatSum ((above P x n).map P) v :=
  h.1.perm ((above_perm n).map P)

/-- So is the number. -/
theorem above_card (e : Nat) : (above P x e).length = (over P x (Finset.range e)).card := by
  rw [(above_perm e).length_eq, Finset.length_toList]

end

end Targets.FiTopkToppSampling
