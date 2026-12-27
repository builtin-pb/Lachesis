import Kernels.AllReduce.PushData

/-! # Adding one word across the ranks

The eight rank inputs use the last values of the four registers per
rank. The output is the corresponding half of a multicast word. -/

namespace Lachesis.AllReduce
set_option maxRecDepth 4096

namespace PushData
variable {R : ℕ → ℕ}

private theorem pair (d : PushData R) (q j : ℕ) (hq : q < 8) (hj : j < 4) : AddPair R q j := by
  have h : AddRank R q := by
    interval_cases q
    · exact d.rank0
    · exact d.rank1
    · exact d.rank2
    · exact d.rank3
    · exact d.rank4
    · exact d.rank5
    · exact d.rank6
    · exact d.rank7
  interval_cases j
  · exact h.pair0
  · exact h.pair1
  · exact h.pair2
  · exact h.pair3

/-- After q ranks, register 321+24q for the first low half and
323+24q for the high half, then pairs six registers apart. -/
private def partialSum (R : ℕ → ℕ) (q k : ℕ) : ℕ :=
  if q=0 then 0 else R (321+24*q+6*(k/2)+2*(k%2))

private theorem step (d : PushData R) (q k : ℕ) (hq : q < 8) (hk : k < 8) :
    ∃ a, Widen (bits (R (136+4*q+k/2)) (16*(k%2)) 16) a ∧
      Plus a (partialSum R q k) (partialSum R (q+1) k) := by
  have h := d.pair q (k/2) hq (by omega)
  unfold partialSum
  rw [ite_eq_right (by omega : q+1 ≠ 0)]
  rcases show k%2 = 0 ∨ k%2 = 1 by omega with e|e
  · simp only [e,Nat.mul_zero,Nat.add_zero]
    rw [← h.x0,show 321+24*(q+1)+6*(k/2) = 345+24*q+6*(k/2) by omega]
    exact ⟨_,h.wide0,h.add0⟩
  · simp only [e,Nat.mul_one]
    rw [← h.x1,show 321+24*(q+1)+6*(k/2)+2 = 347+24*q+6*(k/2) by omega,
      show 321+24*q+6*(k/2)+2 = 323+24*q+6*(k/2) by omega]
    exact ⟨_,h.wide1,h.add1⟩

private theorem last (d : PushData R) (k : ℕ) (hk : k < 8) :
    Plus (partialSum R 8 k) 0 (R (534+k)) := by
  interval_cases k
  · exact d.add0
  · exact d.add1
  · exact d.add2
  · exact d.add3
  · exact d.add4
  · exact d.add5
  · exact d.add6
  · exact d.add7

theorem summed (d : PushData R) (n : PushNarrow R) (k : ℕ) (hk : k < 8) {x : ℕ → ℕ}
    (hx : ∀ q < 8, bits (R (136+4*q+k/2)) (16*(k%2)) 16 = sent (x q)) :
    Summed ((List.range 8).map x) (sent (R (542+k))) := by
  have part (q : ℕ) (hq : q ≤ 8) :
      Added (((List.range q).map x).map sent) (partialSum R q k) := by
    induction q with
    | zero => exact .nil
    | succ q ih =>
      obtain ⟨a,ha,hp⟩ := d.step q k (by omega) hk
      rw [hx q (by omega)] at ha
      rw [List.range_succ,List.map_append,List.map_append]
      exact .snoc (ih (by omega)) ha hp
  exact ⟨_,_,_,part 8 le_rfl,d.last k hk,n.get k hk,rfl⟩

end PushData

theorem push_arithmetic {R : ℕ → ℕ} (d : PushData R) (n : PushNarrow R) (p : PushPack R)
    (k : ℕ) (hk : k < 8) {x : ℕ → ℕ}
    (hx : ∀ q < 8, bits (R (136+4*q+k/2)) (16*(k%2)) 16 = sent (x q)) :
    Summed ((List.range 8).map x) (bits (bits (R 581) (32*(k/2)) 32) (16*(k%2)) 16) := by
  rw [p.get n k hk]
  exact d.summed n k hk hx

#print axioms push_arithmetic

end Lachesis.AllReduce
