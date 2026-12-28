import Kernels.FA4SplitContext.CombineHeader
import Kernels.FA4SplitContext.CombineScheduled

/-! # Locating every vector issue and every loop load by its group -/
namespace Lachesis.FA4SplitContext.Combine
open Front Flow Prepare
open Dispatch (Location Record)
variable {S : Launches} {c : Call} {p a : Launched} {t : S.Thread}
  {i j n d b k m : Nat} {R : Replies} {x : Entry Location} {r : Record}

theorem tail_site (small : R.trips (c.count b) ≤ 9) (lo : secondBar t c p a b+2 ≤ i)
    (hx : (trace t c p a b R)[i]? = some x) :
    (∀ m r, x.shape m r → x.reply r ∧ r.unit = []) ∨
    ∃ j k, i = secondBar t c p a b + 2 + j ∧ k < R.trips (c.count b) ∧
      StepSite (blocks R c p t b) (R.trips (c.count b)) k j x := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le lo
  rw [← List.getElem?_drop,pipeline_drop small] at hx
  by_cases lt : j < (strip (blocks R c p t b) (R.trips (c.count b)) (R.trips (c.count b))).length
  · rw [List.getElem?_append_left lt] at hx
    obtain ⟨k,hk,site⟩ := strip_site hx
    exact .inr ⟨j,k,rfl,hk,site⟩
  rw [List.getElem?_append_right (le_of_not_gt lt)] at hx
  have mem := List.mem_of_getElem? hx
  simp only [closing,List.mem_cons,List.not_mem_nil,or_false] at mem
  left
  rcases mem with rfl|rfl|rfl
  · rintro _ _ rfl; exact ⟨trivial,rfl⟩
  · rintro _ _ ⟨_,_,_,rfl⟩; exact ⟨trivial,rfl⟩
  rintro _ _ rfl; exact ⟨trivial,rfl⟩

theorem no_middle_unit (lo : firstBar t c p a b ≤ i) (hi : i < secondBar t c p a b + 2)
    (hx : (trace t c p a b R)[i]? = some x) (shape : x.shape m r) : r.unit = [] := by
  rw [unfolded,List.getElem?_append_right lo] at hx
  have lt : i - (early t c p a b).length <
      (reduction t c p.ℓ (token c t b) (head c t b) (R.padded (c.count b)) R.max R.sums).length := by
    change i - firstBar t c p a b < _
    unfold secondBar at hi
    simp only [reduction,peakRounds,integerRounds,sumRounds,leader]
    split_ifs at * <;> simp only [List.length_append,List.length_cons,List.length_nil] <;> omega
  rw [List.getElem?_append_left lt] at hx
  by_contra unit
  obtain ⟨_,_,_,_,bad⟩ := perm_reduction (Q:=fun _ _ => False) x
    (List.mem_of_getElem? hx) shape unit
  exact bad

theorem copies_at (small : R.trips (c.count b) ≤ 9)
    (hx : (trace t c p a b R)[i]? = some x) (shape : x.shape m r) (unit : r.unit ≠ []) :
    (∃ v, r = copiedBytes (log_source c p.ℓ b t.2.2.val (startRow c t b))
      (localBytes t (4*slot t.2.2.val) 4) v) ∨
    ∃ k, (k < 3 ∨ k < R.trips (c.count b)) ∧ i+1 = close R t c p a b k ∧
      ∃ v, r = copiedBytes ((blocks R c p t b).src k) (stage t k) v := by
  rcases lt_or_ge i (firstBar t c p a b) with early|later
  · rcases header_copy early hx shape unit with first|⟨k,hk,rest⟩
    · exact .inl first
    exact .inr ⟨k,.inl hk,rest⟩
  have lo : secondBar t c p a b+2 ≤ i :=
    le_of_not_gt fun hi => unit (no_middle_unit later hi hx shape)
  rcases tail_site small lo hx with closed|⟨j,k,rfl,hk,site⟩
  · exact (unit (closed _ _ shape).2).elim
  right
  cases site with
  | weight _ eq =>
    subst x
    obtain ⟨_,rfl⟩ := shape
    exact (unit rfl).elim
  | issue live pos eq =>
    subst x
    exact ⟨k+3,.inr live,by rw [close,←pos,Nat.add_assoc],shape⟩
  | commitStep _ eq | waitStep _ eq =>
    subst x
    cases shape
    exact (unit rfl).elim
  | vector _ _ eq =>
    subst x
    obtain ⟨_,_,rfl⟩ := shape
    exact (unit rfl).elim

end Lachesis.FA4SplitContext.Combine
