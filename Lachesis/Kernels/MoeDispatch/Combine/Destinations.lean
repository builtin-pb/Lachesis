import Kernels.MoeDispatch.Combine.Query

/-! # The lane order of the contributions
The first lane for a distinct destination publishes one map pair.
Compaction thus has exactly the order of erasing duplicate owners. -/

namespace Lachesis.Dispatch
variable {C : Calls} {j r i q : Nat}

theorem first_of_visits (v : visits C j r i q) :
    ∃! k, k < 8 ∧ first C j r i k ∧ owner C j r i k = some q := by
  classical
  obtain ⟨k,hk,own⟩ := v
  have ex : ∃ l, owner C j r i l = some q := ⟨k,own⟩
  have at_ := Nat.find_spec ex
  refine ⟨Nat.find ex,⟨lt_of_le_of_lt (Nat.find_min' ex own) hk,
    ⟨by rw [at_]; rfl,?_⟩,at_⟩,?_⟩
  · intro l lt
    rw [at_]
    exact Nat.find_min ex lt
  rintro l ⟨_,⟨_,prior⟩,eq⟩
  exact (Nat.find_min' ex eq).eq_or_lt.elim Eq.symm (fun lt => (prior _ lt (at_.trans eq.symm)).elim)

namespace Combine.Routes
variable {a : Routes} {slot : Nat → Nat → Nat → Nat}

open Classical in
def Matches (a : Routes) (C : Calls) (j r i : Nat) (slot : Nat → Nat → Nat → Nat) : Prop :=
  ∀ k < 8, a.get k = if first C j r i k then
    (owner C j r i k).map (fun q => (q,slot r q i)) else none

theorem Matches.order_eq (h : a.Matches C j r i slot) :
    a.order.map a.rank = ((List.range 8).filterMap (owner C j r i)).eraseDups := by
  classical
  suffices aux : ∀ n ≤ 8, ((List.range n).filter a.active).map a.rank =
      ((List.range n).filterMap (owner C j r i)).eraseDups from aux 8 le_rfl
  intro n hn
  induction n with
  | zero => rfl
  | succ n ih =>
    have lt : n < 8 := hn
    rw [List.range_succ,List.filter_append,List.map_append,List.filterMap_append,
      List.eraseDups_append,ih lt.le]
    congr 1
    cases eq : owner C j r i n with
    | none =>
      have miss : ¬first C j r i n := by simp [first,eq]
      simp [eq,active,h n lt,miss]
    | some q =>
      have fresh : first C j r i n ↔ q ∉ (List.range n).filterMap (owner C j r i) := by
        simp [first,eq,List.mem_filterMap]
      by_cases yes : first C j r i n
      · have clean := yes.2
        rw [eq] at clean
        simp [eq,active,rank,h n lt,lt,yes,List.removeAll,List.filter_cons]
        rw [ite_eq_left clean]; rfl
      have prior := not_not.mp (mt fresh.mpr yes)
      simp at prior
      simp [eq,active,h n lt,yes,List.removeAll,List.filter_cons]
      obtain ⟨l,hl,hl'⟩ := prior
      rw [ite_eq_right (fun h => h l hl hl')]; rfl

theorem Matches.compacted (h : a.Matches C j r i slot) :
    (List.range a.compact.count).map a.compact.peer =
      ((List.range 8).filterMap (owner C j r i)).eraseDups := by
  rw [← h.order_eq]
  apply List.ext_getElem
  · simp [compact]
  intro k h₁ h₂
  have lt : k < a.order.length := by simpa using h₂
  simp [compact,List.getD_eq_getElem?_getD,lt]

theorem Matches.visit (h : a.Matches C j r i slot) {k : Nat} (hk : k < a.compact.count) :
    visits C j r i (a.compact.peer k) ∧
      a.compact.slot k = slot r (a.compact.peer k) i := by
  classical
  change k < a.order.length at hk
  let u := a.order.getD k 0
  have live : a.active u := by
    apply (List.mem_filter.mp (show u ∈ a.order from ?_)).2
    unfold u
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hk]
    exact List.getElem_mem _
  have hu := live_lane live
  have get := h u hu
  split at get
  case isFalse => simp [active,get] at live
  cases eq : owner C j r i u with
  | none => simp [eq] at get; simp [active,get] at live
  | some q =>
    change visits C j r i (a.rank u) ∧ a.ticket u = slot r (a.rank u) i
    simp only [rank,ticket,hu,ite_true,get,eq,Option.map_some,Option.getD_some]
    exact ⟨⟨u,hu,eq⟩,trivial⟩

theorem Matches.includes (h : a.Matches C j r i slot) (v : visits C j r i q) :
    ∃ k < a.compact.count, a.compact.peer k = q ∧ a.compact.slot k = slot r q i := by
  have mem : q ∈ (List.range a.compact.count).map a.compact.peer := by
    rw [h.compacted,List.mem_eraseDups,List.mem_filterMap]
    obtain ⟨u,hu,eq⟩ := v
    exact ⟨u,List.mem_range.mpr hu,eq⟩
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp mem
  exact ⟨k,List.mem_range.mp hk,rfl,(h.visit (List.mem_range.mp hk)).2⟩

end Combine.Routes
end Lachesis.Dispatch
#print axioms Lachesis.Dispatch.first_of_visits
#print axioms Lachesis.Dispatch.Combine.Routes.Matches.includes
