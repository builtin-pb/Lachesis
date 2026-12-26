import Kernels.TopkMask.LaneOrdinal

/-! # The meeting count of an action list

The only records that count are the offers. A mismatch still has
an offer. This measure therefore works at a cut inside a barrier. -/

namespace Lachesis.TopkMask
open Front Classical

noncomputable def weight (xs : Actions) : Nat :=
  (xs.filter (fun p => decide (Lane.exchanges p.2))).length

namespace weight
variable {xs ys : Actions} {pc i n : Nat} {r : Record}

@[simp] theorem nil : weight [] = 0 := rfl

@[simp] theorem append (xs ys : Actions) :
    weight (xs ++ ys) = weight xs + weight ys := by
  simp [weight]

theorem one (pc : Nat) (r : Record) :
    weight [(pc,r)] = if Lane.exchanges r then 1 else 0 := by
  by_cases h : Lane.exchanges r <;> simp [weight,h]

theorem cons (pc : Nat) (r : Record) (xs : Actions) :
    weight ((pc,r)::xs) = weight [(pc,r)] + weight xs :=
  append [(pc,r)] xs

theorem next (h : xs[i]? = some (pc,r)) :
    weight (xs.take (i+1)) = weight (xs.take i) + if Lane.exchanges r then 1 else 0 := by
  rw [List.take_add_one,h,Option.toList_some,append,one]

theorem quiet (q : Lane.Quiet r) (pc : Nat) : weight [(pc,r)] = 0 := by
  rw [one,ite_eq_right]
  rintro ⟨_,_,_,_,_,h⟩
  exact q h (.inr ⟨_,_,_,rfl⟩)

theorem silent (h : ∀ p r, (p,r) ∈ xs → Lane.Quiet r) : weight xs = 0 := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨pc,r⟩ := p
    rw [cons,quiet (h pc r List.mem_cons_self),ih (fun a b g => h a b (List.mem_cons_of_mem _ g)),
      Nat.zero_add]

@[simp] theorem bar {S : Launches} (t : S.Thread) (pc m : Nat) (v : Told) :
    weight (Bar.item t pc m v) = 1 := by
  unfold Bar.item
  rw [one,ite_eq_left]
  split <;> exact ⟨_,_,_,0,0,rfl⟩

theorem repeat_blocks (seg : Nat → Actions) (c : Nat)
    (h : ∀ j < n, weight (seg j) = c) :
    weight ((List.range n).flatMap seg) = c*n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,append,
      ih (fun j lt => h j (by omega)),h n (by omega),Nat.mul_succ]

theorem before (pre ys : Actions) (i : Nat) :
    weight ((pre ++ ys).take (pre.length+i)) = weight pre + weight (ys.take i) := by
  rw [List.take_append,List.take_of_length_le (by omega),Nat.add_sub_cancel_left,append]

end weight
end Lachesis.TopkMask
