import Proofs.Kit.Value.Exact
import Proofs.Kit.Value.Registers.Values

/-!
# Values through a tree of `max.f32`

Finite inputs and −∞ are closed under max. The result is one of the
actual input words, including in a signed-zero tie. It bounds every
finite input in the real order. The input set can record the leaves of
an arbitrarily shaped tree of two- and three-argument operations.
-/

namespace Lachesis.Float

/-- The comparison needed for a finite lower bound. -/
def Ex.Below (x y : Ex) : Prop :=
  x.fin = true → y.fin = true ∧ (x.toRat : ℝ) ≤ (y.toRat : ℝ)

theorem Ex.Below.refl (x : Ex) : x.Below x := fun h => ⟨h,le_rfl⟩

theorem Ex.Below.trans {x y z : Ex} (h : x.Below y) (g : y.Below z) : x.Below z := by
  intro hx
  obtain ⟨hy,hle⟩ := h hx
  obtain ⟨hz,hle'⟩ := g hy
  exact ⟨hz,hle.trans hle'⟩

theorem over_rat (s : Bool) (n : Nat) {q e : ℤ} (h : e ≤ q) :
    ((Ex.num s n 1 q).toRat : ℝ) = (Ex.over s n 1 (q-e) : ℝ) * 2 ^ e := by
  have hp : (2 : ℝ) ^ (q-e).toNat * 2 ^ e = 2 ^ q := by
    rw [← zpow_natCast,Int.toNat_of_nonneg (by omega),← zpow_add₀ two_ne_zero,sub_add_cancel]
  cases s <;> simp [Ex.toRat,Ex.over,mul_assoc,hp]

private theorem num_max (s t : Bool) (n r : Nat) (q p : ℤ) :
    let x := Ex.num s n 1 q
    let y := Ex.num t r 1 p
    (Ex.pick true false x y = x ∧ y.Below x) ∨ (Ex.pick true false x y = y ∧ x.Below y) := by
  let e := min q p
  let a := Ex.over s n 1 (q-e)
  let b := Ex.over t r 1 (p-e)
  have ord : ((Ex.num s n 1 q).toRat : ℝ) ≤ ((Ex.num t r 1 p).toRat : ℝ) ↔ a ≤ b := by
    rw [over_rat s n (min_le_left q p),over_rat t r (min_le_right q p),mul_le_mul_iff_left₀ (by positivity)]
    exact Int.cast_le
  have rev : ((Ex.num t r 1 p).toRat : ℝ) ≤ ((Ex.num s n 1 q).toRat : ℝ) ↔ b ≤ a := by
    rw [over_rat s n (min_le_left q p),over_rat t r (min_le_right q p),mul_le_mul_iff_left₀ (by positivity)]
    exact Int.cast_le
  simp only [Ex.pick,Ex.cmp,Ex.Below,Ex.fin,true_and,forall_const,ord,rev]
  change (_ ∧ b ≤ a) ∨ (_ ∧ a ≤ b)
  generalize hc : compare a b = c
  cases c with
  | lt => exact .inr ⟨rfl,(compare_lt_iff_lt.mp hc).le⟩
  | gt => exact .inl ⟨rfl,(compare_gt_iff_gt.mp hc).le⟩
  | eq =>
    have h := compare_eq_iff_eq.mp hc
    cases s
    · exact .inl ⟨rfl,h.ge⟩
    · exact .inr ⟨rfl,h.le⟩

/-- The domain of a max reduction with a negative-infinity sentinel. -/
def MaxInput (x : Nat) : Prop :=
  x < 2^32 ∧ ((f32.ex false x).fin = true ∨ x = 0xff800000)

variable {x y z : Nat}

private theorem MaxInput.decoded (h : MaxInput x) :
    (∃ s n q, f32.ex false x = .num s n 1 q) ∨ f32.ex false x = .inf true := by
  rcases h.2 with hf|rfl
  · obtain ⟨t,ht⟩ := Fmt.decode_fin hf
    left
    rw [Fmt.ex,ht]
    exact ⟨_,_,_,rfl⟩
  · exact .inr rfl

theorem MaxInput.round (h : MaxInput x) :
    f32.round .rn false false (f32.ex false x) = some x := by
  rcases h.2 with hf|rfl
  · exact f32_round_ex _ h.1 hf
  · rfl

private theorem picked (hx : MaxInput x) (hy : MaxInput y) :
    let a := f32.ex false x
    let b := f32.ex false y
    (Ex.pick true false a b = a ∧ b.Below a) ∨ (Ex.pick true false a b = b ∧ a.Below b) := by
  rcases hx.decoded with ⟨s,n,q,h⟩|h <;> rcases hy.decoded with ⟨t,r,p,g⟩|g <;> rw [h,g]
  · exact num_max ..
  · exact .inl ⟨rfl,fun h => nomatch h⟩
  · exact .inr ⟨rfl,fun h => nomatch h⟩
  · exact .inl ⟨rfl,.refl _⟩

/-- Every possible result of this subexpression is a maximum of the
input set, with its exact word preserved. -/
def Maxima (s r : Set Nat) : Prop :=
  ∀ x ∈ r, MaxInput x ∧ x ∈ s ∧ ∀ y ∈ s, (f32.ex false y).Below (f32.ex false x)

variable {s t u r p q : Set Nat}

theorem MaxInput.single (hx : MaxInput x) : Maxima {x} {x} := by
  rintro y rfl
  exact ⟨hx,rfl,by rintro z rfl; exact .refl _⟩

private theorem combine (hx : Maxima s {x}) (hy : Maxima t {y}) :
    ∃ z, Maxima (s ∪ t) {z} ∧
      Ex.pick true false (f32.ex false x) (f32.ex false y) = f32.ex false z := by
  obtain ⟨hx,hxs,hx'⟩ := hx x rfl
  obtain ⟨hy,hyt,hy'⟩ := hy y rfl
  rcases picked hx hy with ⟨hp,hl⟩|⟨hp,hl⟩
  · refine ⟨x,?_,hp⟩
    rintro z rfl
    exact ⟨hx,.inl hxs,fun w hw => hw.elim (hx' w) (fun h => (hy' w h).trans hl)⟩
  · refine ⟨y,?_,hp⟩
    rintro z rfl
    exact ⟨hy,.inr hyt,fun w hw => hw.elim (fun h => (hx' w h).trans hl) (hy' w)⟩

private theorem Maxima.at_word (h : Maxima s r) (hx : x ∈ r) : Maxima s {x} := by
  rintro w rfl
  exact h _ hx

/-- A specified single lane determines the entire arithmetic result. -/
theorem scalar {xs : List Nat} {o : Arith} {m : Mode} {f : Fmt} {ftz : Bool}
    (hr : f.round m ftz false (o.eval m (xs.map (f.ex ftz))) = some x)
    (hg : (AluOp.flt o f 1 m ftz false).gives xs y) : y = x := by
  simpa [AluOp.gives,AluOp.apply,AluOp.unspec,hr] using hg

theorem Maxima.two (a : Maxima s p) (b : Maxima t q) : Maxima (s ∪ t)
    ((AluOp.flt (.pick true false 2) f32 1 .rn false false).image [p,q]) := by
  rintro w ⟨ns,hs,hg⟩
  obtain ⟨x,_,hx,ht,rfl⟩ := List.forall₂_cons_left_iff.mp hs
  obtain ⟨y,_,hy,hu,rfl⟩ := List.forall₂_cons_left_iff.mp ht
  cases hu
  obtain ⟨z,hz,hp⟩ := combine (a.at_word hx) (b.at_word hy)
  have he := (hz z rfl).1.round
  rw [← hp] at he
  have hw : w = z := scalar he hg
  exact hz _ hw

theorem Maxima.three (a : Maxima s p) (b : Maxima t q) (c : Maxima u r) :
    Maxima (s ∪ t ∪ u) ((AluOp.flt (.pick true false 3) f32 1 .rn false false).image [p,q,r]) := by
  rintro w ⟨ns,hs,hg⟩
  obtain ⟨x,_,hx,ht,rfl⟩ := List.forall₂_cons_left_iff.mp hs
  obtain ⟨y,_,hy,hu,rfl⟩ := List.forall₂_cons_left_iff.mp ht
  obtain ⟨z,_,hz,hs',rfl⟩ := List.forall₂_cons_left_iff.mp hu
  cases hs'
  obtain ⟨v,hv,hp⟩ := combine (a.at_word hx) (b.at_word hy)
  obtain ⟨n,hn,hq⟩ := combine hv (c.at_word hz)
  have he := (hn n rfl).1.round
  rw [← hq,← hp] at he
  have hw : w = n := scalar he hg
  exact hn _ hw

#print axioms Maxima.two
#print axioms Maxima.three

end Lachesis.Float
