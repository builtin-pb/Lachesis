import Kernels.FA4SplitContext.PartialPeak
import Kernels.FA4Causal.Num

/-! # The maxima of the two red loads on the unmasked path -/

namespace Lachesis.FA4SplitContext.Partial.Read
open FA4Causal (G Greatest words negInf)
open FA4Causal.V (pick_greatest)

private theorem one (x : Nat) : Greatest {x} x :=
  fun _ => ⟨rfl,by rintro a (rfl : a=x); exact .refl _⟩

private theorem drop_bottom {S : Set Nat} {w m : Nat}
    (h : Greatest (S ∪ {negInf}) w) (mem : m ∈ S) : Greatest S w := by
  intro hm
  have inf : Float.MaxInput negInf := ⟨by decide,.inr rfl⟩
  obtain ⟨hw,below⟩ := h (by rintro x (hx|(rfl : x=negInf)); exact hm x hx; exact inf)
  refine ⟨?_,fun x hx => below _ (.inl hx)⟩
  rcases hw with hw|(rfl : w=negInf)
  · exact hw
  rcases (hm m mem).2 with fin|eq
  · exact False.elim (by cases (below m (.inl mem) fin).1)
  rw [eq] at mem
  exact mem

def Red (x : Nat → Nat) (k a : Nat) : Prop :=
  G (.pick true false 32) ((List.range 32).map fun i => x (32*k+i)) a

theorem red_max {x : Nat → Nat} {a b t u v w : Nat} (lo : Red x 0 a) (hi : Red x 1 b)
    (f : G (.pick true false 2) [a,negInf] u)
    (g : G (.pick true false 2) [u,b] v)
    (r : G (.pick true false 2) [v,t] w) :
    Greatest (insert t (words (twice x))) w := by
  let s := fun k => {y | y ∈ (List.range 32).map fun i => x (32*k+i)}
  have pick {k a : Nat} (h : Red x k a) : Greatest (s k) a :=
    pick_greatest h (by simp)
  have ok : Greatest (s 0 ∪ s 1 ∪ {t}) w :=
    FA4Causal.V.Greatest.pair
      (FA4Causal.V.Greatest.pair
        (drop_bottom (m:=x 0) (FA4Causal.V.Greatest.pair (pick lo) (one negInf) f)
          (by exact List.mem_map.mpr ⟨0,List.mem_range.mpr (by decide),rfl⟩))
        (pick hi) g) (one t) r
  suffices s 0 ∪ s 1 ∪ {t} = insert t (words (twice x)) from this ▸ ok
  rw [candidates]
  ext y
  simp only [s,Set.mem_union,Set.mem_setOf_eq,Set.mem_singleton_iff,Set.mem_insert_iff,
    List.mem_map,List.mem_range]
  constructor
  · rintro ((⟨i,h,rfl⟩|⟨i,h,rfl⟩)|rfl)
    · exact .inr ⟨32*0+i,by omega,rfl⟩
    · exact .inr ⟨32*1+i,by omega,rfl⟩
    exact .inl rfl
  rintro (rfl|⟨i,h,rfl⟩)
  · exact .inr rfl
  by_cases early : i < 32
  · exact .inl (.inl ⟨i,early,by simp⟩)
  exact .inl (.inr ⟨i-32,by omega,congrArg x (by omega)⟩)

end Lachesis.FA4SplitContext.Partial.Read
