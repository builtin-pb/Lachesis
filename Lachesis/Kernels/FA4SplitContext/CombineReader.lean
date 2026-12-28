import Kernels.FA4SplitContext.CombineHidden
import Kernels.FA4SplitContext.CombineRoles

/-! # A local read's position in the two barrier epochs -/

namespace Lachesis.FA4SplitContext.Combine.Shared
open Front Flow Prepare Exec
open Dispatch (Location Record)
variable {S : Launches} {c : Call} {t : S.Thread} {p f a : Launched}
  {H : History c S p f a} {b i j k m n d x pc : Nat} {z : State}
  {P : Lane H t b z} {q : Entry Location} {r : Record} {fp : List Location} {v : Val}

inductive Reader (P : Lane H t b z) (i k : Nat) (fp : List Location) : Prop where
  | log (zero : k = 0) (pt : Point P i (firstBar t c p a b+1)) (bytes : fp = logBytes t)
  | index (zero : k = 0) (pt : Point P i (secondBar t c p a b+1)) (bytes : fp = indexBytes t)
  | weight {s j : Nat} (zero : k = 0) (pt : Point P i j) (late : secondBar t c p a b < j)
      (hs : s < 32) (bytes : fp = localBytes t (4*slot (8*s+t.2.2.val/32)) 4)
  | vector {s off : Nat} (zero : k = 0)
      (pt : Point P i (close (expected H t b) t c p a b (s+3)+2))
      (hs : s < (expected H t b).trips (c.count b)) (low : off = 0 ∨ off = 8)
      (bytes : fp = localBytes t (ring s t.2.2.val+off) 8)

private theorem single {ls w} (shape : (read pc ls w).shape m r)
    (hit : (r.own[k]?).bind (·[d]?) = some (.acc ⟨fp,.read .weak .ret v⟩)) :
    k = 0 ∧ fp = ls := by
  obtain ⟨_,rfl⟩ := shape
  cases k <;> cases d <;> simp at hit
  exact ⟨rfl,hit.1.symm⟩

private theorem twin {ls hs w y} (shape : (twins pc ls hs w y).shape m r)
    (hit : (r.own[k]?).bind (·[d]?) = some (.acc ⟨fp,.read .weak .ret v⟩)) :
    k = 0 ∧ (fp = ls ∨ fp = hs) := by
  obtain ⟨_,_,rfl⟩ := shape
  cases k <;> rcases d with _|_|d <;> simp at hit
  · exact ⟨rfl,.inl hit.1.symm⟩
  exact ⟨rfl,.inr hit.1.symm⟩

theorem seen (ht : t.1.val = 2) (pt : Point P i j)
    (hx : (Combine.trace t c p a b (expected H t b))[j]? = some q)
    (shape : q.shape m r)
    (hit : (r.own[k]?).bind (·[d]?) = some (.acc ⟨fp,.read .weak .ret v⟩))
    (local_ : addr x n ∈ fp) : Reader P i k fp := by
  let R := expected H t b
  have small := trips_small H R b
  have no : Hidden q → False := by
    intro hidden
    obtain ⟨_,hs,hj⟩ := Option.bind_eq_some_iff.mp hit
    exact hidden shape fp v (List.mem_flatten.mpr
      ⟨_,List.mem_of_getElem? hs,List.mem_of_getElem? hj⟩) x n local_
  rcases lt_or_ge j (firstBar t c p a b) with lo|hi
  · rw [unfolded,List.getElem?_append_left lo] at hx
    exact (no (Hidden.early _ (List.mem_of_getElem? hx))).elim
  obtain rfl|later := hi.eq_or_lt
  · cases Option.some.inj (hx.symm.trans first_index)
    exact (no .bar).elim
  obtain rfl|later := Nat.eq_or_lt_of_le later
  · cases Option.some.inj (hx.symm.trans read_index)
    obtain ⟨hz,eq⟩ := single shape hit
    exact .log hz pt eq
  rcases lt_or_ge j (firstBar t c p a b+17) with lo|hi
  · obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le later
    rw [series_entry t c p a b R (by omega)] at hx
    exact (no (Hidden.reduction _ (List.mem_of_getElem? hx))).elim
  rcases lt_or_ge j (secondBar t c p a b) with lo|hi'
  · rcases post_at hi lo hx with ⟨_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩
    · exact (no .store).elim
    · exact (no .write).elim
    exact (no .store).elim
  obtain rfl|later := hi'.eq_or_lt
  · cases Option.some.inj (hx.symm.trans second_index)
    exact (no .bar).elim
  obtain rfl|later := Nat.eq_or_lt_of_le later
  · cases Option.some.inj (hx.symm.trans index_read)
    obtain ⟨hz,eq⟩ := single shape hit
    exact .index hz pt eq
  rcases lt_or_ge j (finalGroup R t c p a b) with lo|hi'
  · obtain ⟨g,rfl⟩ := Nat.exists_eq_add_of_le later
    rw [← List.getElem?_drop,pipeline_drop small] at hx
    unfold finalGroup at lo
    rw [List.getElem?_append_left (Nat.lt_of_add_lt_add_left lo)] at hx
    obtain ⟨s,hs,site⟩ := strip_site hx
    cases site with
    | issue _ _ e => subst q; exact (no .copy).elim
    | commitStep _ e => subst q; exact (no .close).elim
    | waitStep _ e => subst q; exact (no .wait).elim
    | weight _ e =>
      subst q
      obtain ⟨hz,eq⟩ := single shape hit
      exact .weight hz pt (by omega) (s:=s) (by omega) eq
    | vector _ pos e =>
      subst q
      obtain ⟨hz,eq⟩ := twin shape hit
      have at_ : Point P i (close R t c p a b (s+3)+2) := by
        rw [show close R t c p a b (s+3)+2 = secondBar t c p a b+2+g by rw [close]; omega]
        exact pt
      rcases eq with eq|eq
      · exact .vector hz at_ hs (.inl rfl) eq
      exact .vector hz at_ hs (.inr rfl) eq
  obtain ⟨g,rfl⟩ := Nat.exists_eq_add_of_le hi'
  rw [←List.getElem?_drop,final_drop small] at hx
  rcases g with _|_|_|g <;> simp at hx <;> subst q
  · exact (no .wait).elim
  · obtain ⟨_,_,_,rfl⟩ := shape
    cases k <;> rcases d with _|_|d <;> simp at hit
  cases shape
  cases k <;> cases d <;> simp at hit

end Lachesis.FA4SplitContext.Combine.Shared
