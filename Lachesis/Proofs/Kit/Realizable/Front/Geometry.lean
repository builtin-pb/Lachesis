import Proofs.Kit.TensorSeparation
import Mathlib.Data.List.Sort
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Global bytes at two in-bounds coordinates

Prove the arithmetic guarantee described at Tmap.Ok under the missing
first-axis width check. Axes arrive in descriptor order. We need not
assume the strides are monotone, or that there are no axes of size one.
-/

namespace Lachesis.Realizable.Geometry

abbrev AxisPair := Axis × Nat × Nat

def offset (ls : List AxisPair) (f : Nat × Nat → Nat) := (ls.map fun p => f p.2 * p.1.stride).sum

def nested (a b : AxisPair) :=
  a.1.size * a.1.stride ≤ b.1.stride ∨ b.1.size * b.1.stride ≤ a.1.stride

def large (p : AxisPair) : Bool := 1 < p.1.size

/-- Sort only for the proof. After removing any leading unit axes, the
lower digits of either address must fit below the first stride. -/
theorem digits {b c w : Nat} (hb : b < w) (hc : c < w) (ls : List AxisPair)
    (inside : ∀ p ∈ ls, (1 < p.1.size → w ≤ p.1.stride) ∧ p.2.1 < p.1.size ∧ p.2.2 < p.1.size)
    (hr : (ls.filter large).Pairwise nested)
    (order : ls.Pairwise fun x y => y.1.stride ≤ x.1.stride) :
    (∀ n, w ≤ n → (∀ p ∈ ls, 1 < p.1.size → p.1.size * p.1.stride ≤ n) →
      offset ls Prod.fst + b < n ∧ offset ls Prod.snd + c < n) ∧
    (offset ls Prod.fst + b = offset ls Prod.snd + c → b = c ∧ ∀ p ∈ ls, p.2.1 = p.2.2) := by
  induction ls with
  | nil => simp [offset]; omega
  | cons a xs ih =>
    have ⟨hw,hx,hy⟩ := inside a (by simp)
    have ht : ∀ p ∈ xs, (1 < p.1.size → w ≤ p.1.stride) ∧ p.2.1 < p.1.size ∧ p.2.2 < p.1.size :=
      fun p hp => inside p (by simp [hp])
    have ⟨ho,htail⟩ := List.pairwise_cons.mp order
    have E (f) : offset (a::xs) f = f a.2 * a.1.stride + offset xs f := rfl
    rw [E,E]
    by_cases h : 1 < a.1.size
    · have hw := hw h
      have ⟨rel,rest⟩ := List.pairwise_cons.mp (by
        simpa only [List.filter_cons,show large a = true from decide_eq_true h, ite_true] using hr :
        (a :: xs.filter large).Pairwise nested)
      have ⟨upper,inj⟩ := ih ht rest htail
      have ⟨u,v⟩ := upper _ hw (by
        intro p hp h1
        have h2 := ho p hp
        have gt : p.1.stride < a.1.size * a.1.stride :=
          lt_of_le_of_lt h2 (by simpa using Nat.mul_lt_mul_of_pos_right h (show 0 < a.1.stride by omega))
        exact (rel p (List.mem_filter.mpr ⟨hp,decide_eq_true h1⟩)).resolve_left gt.not_ge)
      constructor
      · intro n _ cap
        have limit := cap a (by simp) h
        have x := le_trans (Nat.mul_le_mul_right a.1.stride hx) limit
        have y := le_trans (Nat.mul_le_mul_right a.1.stride hy) limit
        rw [Nat.succ_mul] at x y
        omega
      · intro eq
        have ee : a.2.1 = a.2.2 := by
          rcases lt_trichotomy a.2.1 a.2.2 with lt | he | gt
          · have hx' := Nat.mul_le_mul_right a.1.stride lt
            rw [Nat.succ_mul] at hx'
            omega
          · exact he
          · have hy' := Nat.mul_le_mul_right a.1.stride gt
            rw [Nat.succ_mul] at hy'
            omega
        rw [ee] at eq
        obtain ⟨e,tail⟩ := inj (by omega)
        exact ⟨e, fun p hp => (List.mem_cons.mp hp).elim (fun he => he ▸ ee) (tail p)⟩
    · have ha : large a = false := decide_eq_false h
      rw [List.filter_cons,ite_eq_right (by simp [ha])] at hr
      have ⟨upper,inj⟩ := ih ht hr htail
      have e : a.2.1 = 0 := by omega
      have f : a.2.2 = 0 := by omega
      simp only [e,f,Nat.zero_mul,Nat.zero_add]
      refine ⟨fun n hn hcap => upper n hn (fun p hp => hcap p (by simp [hp])),fun eq => ?_⟩
      obtain ⟨bc,tail⟩ := inj eq
      exact ⟨bc, fun p hp => (List.mem_cons.mp hp).elim (fun he => he ▸ e.trans f.symm) (tail p)⟩

/-- Within each in-bounds element, the given byte determines every
coordinate and its offset within the element. -/
theorem separate {m : Tmap} (ok : m.Ok) {a : Axis} (first : m.axes.head? = some a)
    (width : a.stride ≤ 16) {b c : Nat} (hb : b < a.stride) (hc : c < a.stride)
    (ls : List AxisPair) (axes : ls.map Prod.fst = m.axes)
    (inside : ∀ p ∈ ls, p.2.1 < p.1.size ∧ p.2.2 < p.1.size)
    (eq : offset ls Prod.fst + b = offset ls Prod.snd + c) :
    b = c ∧ ∀ p ∈ ls, p.2.1 = p.2.2 := by
  have sizes : ∀ x ∈ m.axes, 1 < x.size → a.stride ≤ x.stride := by
    intro x hx hs
    have hp := (List.all_eq_true.mp ok.2.1 x hx)
    simp only [decide_eq_true_eq] at hp
    have := hp.1 hs
    have hh := ok.2.2.1
    cases h : m.axes with
    | nil => rw [h] at hx; contradiction
    | cons y ys =>
      rw [h] at hx first hh
      obtain rfl : y = a := Option.some.inj first
      rcases List.mem_cons.mp hx with rfl | ht
      · exact le_rfl
      · have hm := List.all_eq_true.mp hh x ht
        simp only [decide_eq_true_eq] at hm
        have := Tmap.sixteen hm.2
        omega
  let rel (x y : AxisPair) : Bool := y.1.stride ≤ x.1.stride
  have perm := List.mergeSort_perm ls rel
  have hsort : (ls.mergeSort rel).Pairwise (fun x y => y.1.stride ≤ x.1.stride) := by
    have ord := List.pairwise_mergeSort (le := rel)
      (by intro x y z; simp only [rel,decide_eq_true_eq]; omega)
      (by intro x y; simp only [rel,Bool.or_eq_true,decide_eq_true_eq]; omega) ls
    simpa only [rel,decide_eq_true_eq] using ord
  have pairs := ok.2.2.2.1
  rw [←axes,List.filter_map,List.pairwise_map] at pairs
  have hpair : (ls.filter large).Pairwise nested := pairs
  have digit := digits hb hc _ (by
    intro p hp
    have h := perm.mem_iff.mp hp
    exact ⟨sizes _ (axes ▸ List.mem_map_of_mem h),inside p h⟩)
    (hpair.perm (perm.filter large).symm (fun h => Or.symm h)) hsort
  have off (f) : offset (ls.mergeSort rel) f = offset ls f :=
    (perm.map (fun p : AxisPair => f p.2 * p.1.stride)).sum_eq
  have res := digit.2 (by rw [off,off,eq])
  exact ⟨res.1,fun p hp => res.2 p (perm.mem_iff.mpr hp)⟩

#print axioms separate

end Lachesis.Realizable.Geometry
