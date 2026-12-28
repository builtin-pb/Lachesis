import Kernels.FA4SplitContext.PartialOp
import Kernels.FA4SplitContext.PartialPeak

/-! # The pair and triple maxima of the masked block -/

namespace Lachesis.FA4SplitContext.Partial.Read
open Front Flow
open FA4Causal (words Greatest G)
open FA4Causal.V (pickO)

private theorem single (x : Nat) : Greatest {x} x :=
  fun _ => ⟨rfl,by rintro a (rfl : a = x); exact .refl _⟩

private def group (v : Nat → Nat) (k n : Nat) : Set Nat :=
  {w | ∃ j < n, w = v (8*j+2*k) ∨ w = v (8*j+2*k+1)}

private theorem pair (v : Nat → Nat) (k : Nat) :
    group v k 1 = {v (2*k)} ∪ {v (2*k+1)} := by
  ext w
  simp [group,Nat.lt_one_iff,or_comm]

private theorem plus (v : Nat → Nat) (k n : Nat) :
    group v k (n+1) = group v k n ∪ {v (8*n+2*k)} ∪ {v (8*n+2*k+1)} := by
  ext w
  simp only [group,Set.mem_setOf_eq,Set.mem_union,Set.mem_singleton_iff]
  constructor
  · rintro ⟨j,h,eq⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl|lt
    · exact eq.imp Or.inr id
    exact .inl (.inl ⟨j,lt,eq⟩)
  rintro ((⟨j,lt,eq⟩|left)|right)
  · exact ⟨j,by omega,eq⟩
  · exact ⟨n,by omega,.inl left⟩
  exact ⟨n,by omega,.inr right⟩

private theorem complete (v : Nat → Nat) :
    group v 0 8 ∪ group v 1 8 ∪ group v 2 8 ∪ group v 3 8 = words (twice v) := by
  rw [candidates]
  ext w
  simp only [Set.mem_union,Set.mem_setOf_eq,group]
  constructor
  · rintro (((⟨j,h,rfl|rfl⟩|⟨j,h,rfl|rfl⟩)|⟨j,h,rfl|rfl⟩)|⟨j,h,rfl|rfl⟩) <;>
      exact ⟨_,by omega,rfl⟩
  rintro ⟨i,hi,rfl⟩
  have shown (k : Nat) (hk : i%8/2=k) : v i ∈ group v k 8 := by
    refine ⟨i/8,by omega,?_⟩
    rcases Nat.mod_two_eq_zero_or_one i with h|h
    · left; congr 1; omega
    right; congr 1; omega
  rcases (by omega : i%8/2=0 ∨ i%8/2=1 ∨ i%8/2=2 ∨ i%8/2=3) with a|a|a|a
  · exact .inl (.inl (.inl (shown 0 a)))
  · exact .inl (.inl (.inr (shown 1 a)))
  · exact .inl (.inr (shown 2 a))
  exact .inr (shown 3 a)

noncomputable def maxima (p : Nat) (Y : Nat → Nat) :=
  ((List.range 4).all fun k =>
    atPC (p+k) (.alu (pickO 2) (dst (p+k)) [.reg (Y (2*k)),.reg (Y (2*k+1))]) &&
    ((List.range 7).all fun j =>
      let a := p+4*j+k
      let i := 8*(j+1)+2*k
      atPC (a+4) (.alu (pickO 3) (dst (a+4)) [.reg (dst a),.reg (Y i),.reg (Y (i+1))]))) &&
  atPC (p+32) (.alu (pickO 2) (dst (p+32)) [.reg (dst (p+28)),.reg (dst (p+29))]) &&
  atPC (p+33) (.alu (pickO 3) (dst (p+33))
    [.reg (dst (p+32)),.reg (dst (p+30)),.reg (dst (p+31))])

theorem maximum {p : Nat} {Y f : Nat → Nat} (facts : Facts f p 34) (sites : maxima p Y) :
    Greatest (words (twice fun i => f (Y i))) (f (dst (p+33))) := by
  simp only [maxima,Bool.and_eq_true,List.all_eq_true,List.mem_range] at sites
  obtain ⟨⟨h,a⟩,b⟩ := sites
  let v := fun i => f (Y i)
  have grouped (k : Nat) (hk : k < 4) (j : Nat) (hj : j < 8) :
      Greatest (group v k (j+1)) (f (dst (p+4*j+k))) := by
    induction j with
    | zero =>
      rw [pair]
      exact FA4Causal.V.Greatest.pair (single _) (single _)
        (facts.atPC (p+k) (by omega) (by omega) (h k hk).1)
    | succ j ih =>
      rw [plus,show p+4*(j+1)+k = p+4*j+k+4 by omega]
      exact FA4Causal.V.Greatest.trio (ih (by omega)) (single _) (single _)
        (facts.atPC _ (by omega) (by omega) ((h k hk).2 j (by omega)))
  have got (k : Nat) (hk : k < 4) :
      Greatest (group v k 8) (f (dst (p+(28+k)))) := by
    rw [←Nat.add_assoc]
    exact grouped k hk 7 (by decide)
  rw [←complete]
  exact FA4Causal.V.Greatest.trio
    (FA4Causal.V.Greatest.pair (got 0 (by decide)) (got 1 (by decide))
      (facts.atPC (p+32) (by omega) (by omega) a)) (got 2 (by decide)) (got 3 (by decide))
    (facts.atPC (p+33) (by omega) (by omega) b)

end Lachesis.FA4SplitContext.Partial.Read
