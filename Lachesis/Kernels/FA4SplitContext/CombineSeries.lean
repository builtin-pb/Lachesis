import Kernels.FA4SplitContext.CombineExpected
import Kernels.FA4SplitContext.CombineCold

/-! # The three butterflies share a fixed meeting order

For each of the fifteen ordinals all lanes in a warp agree on a site
and operand table, including the floating exchanges whose operands are
chosen by the PTX execution.
-/

namespace Lachesis.FA4SplitContext.Combine
open Front Flow Prepare
open Dispatch (Location)
variable {S : Launches} {c : Call} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {i j k n l m b pc : Nat} {z : State}

def series (t : S.Thread) (log : Nat → Nat) (v s : Nat → Nat → Nat) :=
  let e := S.prog.env t
  peakRounds e log v ++ integerRounds e log ++ sumRounds e log v s

theorem series_length (t : S.Thread) (log : Nat → Nat) (v s : Nat → Nat → Nat) :
    (series t log v s).length = 15 := rfl

theorem series_entry (t : S.Thread) (c : Call) (p a : Launched) (b : Nat) (R : Replies)
    (hi : i < 15) :
    (trace t c p a b R)[firstBar t c p a b + 2 + i]? =
      (series t (R.padded (c.count b)) R.max R.sums)[i]? := by
  let xs := series t (R.padded (c.count b)) R.max R.sums
  rw [unfolded,firstBar,Nat.add_assoc,List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left,Nat.add_comm 2]
  simp only [reduction,List.cons_append,List.getElem?_cons_succ]
  rw [← List.append_assoc,← List.append_assoc]
  change ((xs ++ _) ++ _)[i]? = _
  rw [List.append_assoc xs]
  exact List.getElem?_append_left (show i < xs.length from hi)

theorem series_quiet (t : S.Thread) (log : Nat → Nat) (v s : Nat → Nat → Nat) :
    ∀ x ∈ series t log v s, Shared.Quiet t x := by
  simp [series,peakRounds,integerRounds,sumRounds,Shared.exchange_quiet,Shared.options_quiet]

private theorem as_table (H : History c S p f a) (t : S.Thread) (b : Nat) (i : Nat) (hi : i < 15) :
    ∃ pc values, ∀ u : S.Thread, u.2.1.val = t.2.1.val → u.2.2.val/32 = t.2.2.val/32 →
      ∃ x, (series u ((expected H t b).padded (c.count b)) (expected H t b).max (expected H t b).sums)[i]? =
        some x ∧ Meeting H u (scanCount b + 1 + i) pc values x := by
  let log := (expected H t b).padded (c.count b)
  let v := (expected H t b).max
  let s := (expected H t b).sums
  let a := votes log
  let a₁ := higher a 16
  let a₂ := higher a₁ 8
  let a₃ := higher a₂ 4
  let a₄ := higher a₃ 2
  interval_cases i
  · exact ⟨251,log,fun _ _ _ => ⟨_,rfl,.fixed _⟩⟩
  · refine ⟨256,v 8,?_⟩
    intro u ux uw
    refine ⟨_,rfl,?_⟩
    unfold v
    simp only [expected,← ux,← uw]
    exact .variableWord _
  · refine ⟨258,v 4,?_⟩
    intro u ux uw
    refine ⟨_,rfl,?_⟩
    unfold v
    simp only [expected,← ux,← uw]
    exact .variableWord _
  · refine ⟨260,v 2,?_⟩
    intro u ux uw
    refine ⟨_,rfl,?_⟩
    unfold v
    simp only [expected,← ux,← uw]
    exact .variableWord _
  · refine ⟨262,v 1,?_⟩
    intro u ux uw
    refine ⟨_,rfl,?_⟩
    unfold v
    simp only [expected,← ux,← uw]
    exact .variableWord _
  · exact ⟨266,a,fun _ _ _ => ⟨_,rfl,.fixed _⟩⟩
  · exact ⟨268,a₁,fun _ _ _ => ⟨_,rfl,.fixed _⟩⟩
  · exact ⟨270,a₂,fun _ _ _ => ⟨_,rfl,.fixed _⟩⟩
  · exact ⟨272,a₃,fun _ _ _ => ⟨_,rfl,.fixed _⟩⟩
  · exact ⟨274,a₄,fun _ _ _ => ⟨_,rfl,.fixed _⟩⟩
  · refine ⟨283,s 16,?_⟩
    intro u ux uw
    refine ⟨_,rfl,?_⟩
    unfold s
    simp only [expected,← ux,← uw]
    exact .variableWord _
  · refine ⟨285,s 8,?_⟩
    intro u ux uw
    refine ⟨_,rfl,?_⟩
    unfold s
    simp only [expected,← ux,← uw]
    exact .variableWord _
  · refine ⟨287,s 4,?_⟩
    intro u ux uw
    refine ⟨_,rfl,?_⟩
    unfold s
    simp only [expected,← ux,← uw]
    exact .variableWord _
  · refine ⟨289,s 2,?_⟩
    intro u ux uw
    refine ⟨_,rfl,?_⟩
    unfold s
    simp only [expected,← ux,← uw]
    exact .variableWord _
  · refine ⟨291,s 1,?_⟩
    intro u ux uw
    refine ⟨_,rfl,?_⟩
    unfold s
    simp only [expected,← ux,← uw]
    exact .variableWord _

theorem at_round (H : History c S p f a) (t : S.Thread) (b : Nat) (i : Nat) (hi : i < 15) :
    ∃ pc values, ∀ u : S.Thread, u.2.1.val = t.2.1.val → u.2.2.val/32 = t.2.2.val/32 →
      ∃ x, (trace u c p a b (expected H u b))[firstBar u c p a b + 2 + i]? =
        some x ∧ Meeting H u (scanCount b + 1 + i) pc values x := by
  obtain ⟨pc,values,all⟩ := as_table H t b i hi
  refine ⟨pc,values,?_⟩
  intro u ux uw
  obtain ⟨_,v,s,_⟩ := expected_same H b ux uw
  rw [series_entry _ _ _ _ _ _ hi,padded_same H b ux uw,v,s]
  exact all u ux uw

end Lachesis.FA4SplitContext.Combine
